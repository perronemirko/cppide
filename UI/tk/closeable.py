"""
ttk.Notebook with a close button on each tab. Split from UI/tk/app.py (class CloseableNotebook).
"""
import bisect
import codecs
import fcntl
import glob
import json
import os
import platform
import queue
import re
import shlex
import shutil
import signal
import struct
import subprocess
import sys
import tempfile
import termios
import threading
import time
import traceback
import urllib.parse
import urllib.request
from pathlib import Path
import tkinter as tk
import tkinter.font as tkfont
from tkinter import ttk, filedialog, messagebox, simpledialog


class CloseableNotebook(ttk.Notebook):
    """ttk.Notebook con una X su ogni scheda (click sinistro sulla X o click centrale sulla scheda)."""
    _style_ready = False
    _imgs = ()

    def __init__(self, master, on_close, **kw):
        self.on_close = on_close
        if self._init_style(master):
            kw["style"] = "CustomNotebook"
        super().__init__(master, **kw)
        self._pressed = None
        self.bind("<ButtonPress-1>", self._press, True)
        self.bind("<ButtonRelease-1>", self._release)
        self.bind("<ButtonRelease-2>", self._middle)

    @classmethod
    def _init_style(cls, master):
        if cls._style_ready:
            return True
        try:
            def x_image(name, color):
                im = tk.PhotoImage(master=master, name=name, width=10, height=10)
                for i in range(1, 9):
                    for x in (i, min(i + 1, 9)):
                        im.put(color, to=(x, i))
                        im.put(color, to=(9 - x, i))
                return im

            cls._imgs = (x_image("img_close", "#8a8a8a"), x_image("img_closeactive", "#e04848"),
                         x_image("img_closepressed", "#a02020"))
            st = ttk.Style(master)
            st.element_create("close", "image", "img_close",
                              ("active", "pressed", "!disabled", "img_closepressed"),
                              ("active", "!disabled", "img_closeactive"), border=8, sticky="")
            st.layout("CustomNotebook", [("CustomNotebook.client", {"sticky": "nswe"})])
            st.layout("CustomNotebook.Tab", [("CustomNotebook.tab", {"sticky": "nswe", "children": [
                ("CustomNotebook.padding", {"side": "top", "sticky": "nswe", "children": [
                    ("CustomNotebook.focus", {"side": "top", "sticky": "nswe", "children": [
                        ("CustomNotebook.label", {"side": "left", "sticky": ""}),
                        ("CustomNotebook.close", {"side": "left", "sticky": ""})]})]})]})])
            cls._style_ready = True
            return True
        except tk.TclError:
            return False

    def _tab_at(self, x, y):
        try:
            return self.index(f"@{x},{y}")
        except tk.TclError:
            return None

    def _press(self, e):
        if "close" in self.identify(e.x, e.y):
            self._pressed = self._tab_at(e.x, e.y)
            self.state(["pressed"])
            return "break"

    def _release(self, e):
        if not self.instate(["pressed"]):
            return
        self.state(["!pressed"])
        idx = self._tab_at(e.x, e.y)
        if idx is not None and idx == self._pressed and "close" in self.identify(e.x, e.y):
            self.on_close(self.nametowidget(self.tabs()[idx]))
        self._pressed = None

    def _middle(self, e):
        idx = self._tab_at(e.x, e.y)
        if idx is not None:
            self.on_close(self.nametowidget(self.tabs()[idx]))
