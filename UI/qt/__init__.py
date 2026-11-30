"""Backend Qt (PySide6) di CppIDE: structure base della finestra in app.py."""
from .app import App


def create(folder=None):
    """Crea la window principale. Without folder reopen the last project."""
    from PySide6.QtWidgets import QApplication
    app = QApplication()
    window = App(folder)
    window._qapp = app  # keep QApplication alive during show()
    return window


def run(window):
    """Open the window and return the exit code."""
    window.show()
    return window._qapp.exec()  # PySide6: show() non-blocking, serve exec() loop event


def __getattr__(name):  # compatibility with who imports App directly
    from . import app as _app
    return getattr(_app, name)
