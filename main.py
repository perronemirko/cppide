#!/usr/bin/env python3
"""CppIDE - mini IDE per C++ in Python.

Entry point: sceglie il backend dell'interfaccia e avvia la finestra.

Uso:
    python3 main.py [cartella_progetto]           # auto: Qt se PySide6, altrimenti Tkinter
    python3 main.py --ui qt [cartella_progetto]   # forza Qt (fallback automatico su Tkinter)
    python3 main.py --ui tk [cartella_progetto]   # forza Tkinter

Le interfacce vivono in UI/:
    UI/tk/  logica completa dell'IDE (Tkinter, libreria standard)
    UI/qt/  struttura base della finestra Qt (PySide6)

Requisiti (Linux):  sudo apt install python3-tk clangd cmake ripgrep lldb gdb git
Opzionale per Qt:   pip install PySide6
"""
import argparse
import os
import sys


def parse_args(argv=None):
    p = argparse.ArgumentParser(
        prog="main.py",
        description="CppIDE - mini IDE per C++. Selettore interfaccia: --ui qt|tk "
                    "(default auto: Qt se PySide6 e' installato, altrimenti Tkinter).")
    p.add_argument("--ui", choices=("qt", "tk"), default="tk",
                   help="backend dell'interfaccia (default: automatico)")
    p.add_argument("project", nargs="?", default=None,
                   help="cartella del progetto da aprire (default: ultimo progetto salvato)")
    return p.parse_args(argv)


def main(argv=None):
    args = parse_args(argv)
    folder = args.project if os.path.isdir(args.project or "") else None
    from UI import launch  # import qui dentro: --help non carica le GUI
    return launch(ui=args.ui, folder=folder)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(0)
