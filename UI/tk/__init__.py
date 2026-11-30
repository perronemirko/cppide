"""Backend Tkinter di CppIDE (logica completa dell'IDE in app.py)."""
from .app import App


def create(folder=None):
    """Crea la finestra principale. Senza cartella riapre l'ultimo progetto."""
    return App(folder)


def run(window):
    window.mainloop()
    return 0
