"""Selettore dell'interfaccia grafica di CppIDE.

Backend disponibili (cartella UI/):
  - 'tk': Tkinter, libreria standard        -> UI/tk/app.py
  - 'qt': Qt via PySide6 (struttura base)   -> UI/qt/app.py

Scelta:
    python3 main.py [cartella]           # auto: Qt se PySide6 e' installato, altrimenti Tkinter
    python3 main.py --ui qt [cartella]   # forza Qt; fallback automatico su Tkinter se PySide6 assente
    python3 main.py --ui tk [cartella]   # forza Tkinter
"""
import importlib.util

UI_NAMES = ("tk", "qt")


def has_qt():
    """True se PySide6 e' importabile."""
    return importlib.util.find_spec("PySide6") is not None


def pick_ui(ui=None):
    """Risolvi il backend da usare. Ritorna (nome, avviso_o_None).

    ui=None  -> 'qt' se disponibile, altrimenti 'tk'
    ui='qt'  -> 'qt'; se PySide6 non e' installato fa fallback su 'tk' con un avviso
    ui='tk'  -> 'tk'
    """
    if ui is not None and ui not in UI_NAMES:
        raise SystemExit("UI non valida: %r (usa 'qt' o 'tk')" % (ui,))
    if ui == "qt" or (ui is None and has_qt()):
        if has_qt():
            return "qt", None
        return "tk", ("[CppIDE] PySide6 non installato: fallback su Tkinter. "
                      "Per la UI Qt: pip install PySide6")
    return "tk", None


def launch(ui=None, folder=None):
    """Crea e avvia la finestra dell'IDE con il backend scelto. Ritorna il codice di uscita."""
    name, warn = pick_ui(ui)
    if warn:
        print(warn)
    module = importlib.import_module(".%s" % name, __name__)
    window = module.create(folder)
    return module.run(window)
