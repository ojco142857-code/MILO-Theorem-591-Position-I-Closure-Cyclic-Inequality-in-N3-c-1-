import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CuadradosMagicos3x3.Nivel3

/--
Teorema #591 del Índice Maestro de MILO (`cierre_posI_mm_mp_c1`).
Extracto puro autocontenido de `FORMAL_N3/AuditoriaSeccion8_10.lean` (líneas 62--80).
-/
theorem cierre_posI_mm_mp_c1
    (F Q W : ℤ)
    (hQ : 0 < Q)
    (hW : 0 < W)
    (hF2QW : F ^ 2 < Q * W)
    (hQ2FW : Q ^ 2 < F * W)
    (hW2FQ : W ^ 2 < F * Q) :
    False := by
  have hQ2pos : 0 < Q ^ 2 := by positivity
  have hW2pos : 0 < W ^ 2 := by positivity
  have hQWpos : 0 < Q * W := mul_pos hQ hW
  have h1 : Q ^ 2 * W ^ 2 < (F * W) * (F * Q) :=
    mul_lt_mul'' hQ2FW hW2FQ (le_of_lt hQ2pos) (le_of_lt hW2pos)
  have h2 : (Q * W) * (Q * W) < (Q * W) * F ^ 2 := by
    have hr1 : (Q * W) * (Q * W) = Q ^ 2 * W ^ 2 := by ring
    have hr2 : (Q * W) * F ^ 2 = (F * W) * (F * Q) := by ring
    linarith only [h1, hr1, hr2]
  have hQW_lt : Q * W < F ^ 2 := lt_of_mul_lt_mul_left h2 (le_of_lt hQWpos)
  linarith only [hF2QW, hQW_lt]

#print axioms cierre_posI_mm_mp_c1

end CuadradosMagicos3x3.Nivel3
