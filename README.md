# cppide
simple cpp ide written in vibecoding

## Uso

```sh
python3 main.py [cartella_progetto]           # auto: Qt se PySide6 installato, altrimenti Tkinter
python3 main.py --ui qt [cartella_progetto]   # forza Qt (fallback automatico su Tkinter)
python3 main.py --ui tk [cartella_progetto]   # forza Tkinter
```

Senza cartella riapre l'ultimo progetto salvato.

## Struttura

- `main.py` — entry point con selettore dell'interfaccia (`--ui qt|tk`)
- `UI/` — interfacce grafiche
  - `UI/tk/app.py` — logica completa dell'IDE (Tkinter, solo libreria standard)
  - `UI/qt/app.py` — struttura base della finestra Qt (PySide6): menu, albero file, editor, output
- `cppide/` — moduli puri (config, file, syntax, docs, asm)

## Requisiti

```sh
sudo apt install python3-tk clangd cmake ripgrep lldb gdb git   # Linux
pip install PySide6                                             # opzionale: UI Qt
```
