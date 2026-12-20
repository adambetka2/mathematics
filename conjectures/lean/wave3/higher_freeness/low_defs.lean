module
public import wave3.higher_freeness.wave
public import wave3.higher_freeness.bridge
@[expose] public section
namespace Wave3.HigherFreeness.Low
open Certifier Seven

structure Data (n : ℕ) where
  ord : Fin n → ℕ × ℕ
  freq : Fin n → G
  amp : Fin n → Fin 7 → G

variable {n : ℕ}

def ipow : ℕ → G
  | 0 => (1,0)
  | j+1 => prod (ipow j) (0,1)

def term (D : Data n) (i j : Fin n) (l : Fin 7) :=
  prod (D.amp i l) (prod (ipow ((D.ord j).1 + (D.ord j).2))
    (mon (D.ord j) ((D.freq i).1,(D.freq i).2+ell l),0))

def raw (D : Data n) (i j : Fin n) : P :=
  List.ofFn fun l : Fin 7 =>
    let a := term D i j l
    let b := term D i j l.rev
    (a.1+b.1,a.2-b.2)
end Wave3.HigherFreeness.Low
