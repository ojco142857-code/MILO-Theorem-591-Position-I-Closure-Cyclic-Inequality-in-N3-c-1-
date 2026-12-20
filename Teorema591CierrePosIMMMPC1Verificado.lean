import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Teorema591

/--
Teorema #591 del Índice Maestro de MILO (`cierre_posI_mm_mp_c1`, Sección 8.10,
`FORMAL_N3/AuditoriaSeccion8_10.lean` líneas 62--80).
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

/--
Motor 1 (Identidad de suma de cuadrados y cierre incondicional sin hipótesis de signo):
Para cualesquiera `F Q W : ℤ`, `2 * ((F^2 - Q*W) + (Q^2 - F*W) + (W^2 - F*Q)) = (F - Q)^2 + (Q - W)^2 + (W - F)^2`.
En particular, basta con dos desigualdades débiles y una estricta (`F^2 ≤ Q*W`, `Q^2 ≤ F*W`,
`W^2 < F*Q`) para obtener contradicción sin asumir `0 < Q` ni `0 < W`.
-/
theorem identidad_suma_cuadrados_y_cierre_sin_signo :
    (∀ F Q W : ℤ,
      2 * ((F ^ 2 - Q * W) + (Q ^ 2 - F * W) + (W ^ 2 - F * Q)) =
        (F - Q) ^ 2 + (Q - W) ^ 2 + (W - F) ^ 2) ∧
    (∀ F Q W : ℤ, F ^ 2 ≤ Q * W → Q ^ 2 ≤ F * W → W ^ 2 < F * Q → False) := by
  have hid : ∀ F Q W : ℤ,
      2 * ((F ^ 2 - Q * W) + (Q ^ 2 - F * W) + (W ^ 2 - F * Q)) =
        (F - Q) ^ 2 + (Q - W) ^ 2 + (W - F) ^ 2 := by
    intro F Q W; ring
  refine ⟨hid, ?_⟩
  intro F Q W h1 h2 h3
  have hsq1 : 0 ≤ (F - Q) ^ 2 := sq_nonneg (F - Q)
  have hsq2 : 0 ≤ (Q - W) ^ 2 := sq_nonneg (Q - W)
  have hsq3 : 0 ≤ (W - F) ^ 2 := sq_nonneg (W - F)
  have h := hid F Q W
  linarith

/--
Motor 2 (Caracterización exacta del sistema cíclico débil):
Para cualesquiera `F Q W : ℤ`, el sistema débil `F^2 ≤ Q*W ∧ Q^2 ≤ F*W ∧ W^2 ≤ F*Q`
equivale exactamente a la diagonal `F = Q ∧ Q = W`.
-/
theorem caracterizacion_igualdad_ciclica_FQW (F Q W : ℤ) :
    (F ^ 2 ≤ Q * W ∧ Q ^ 2 ≤ F * W ∧ W ^ 2 ≤ F * Q) ↔ (F = Q ∧ Q = W) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hid : 2 * ((F ^ 2 - Q * W) + (Q ^ 2 - F * W) + (W ^ 2 - F * Q)) =
        (F - Q) ^ 2 + (Q - W) ^ 2 + (W - F) ^ 2 := by ring
    have hsq1 : 0 ≤ (F - Q) ^ 2 := sq_nonneg (F - Q)
    have hsq2 : 0 ≤ (Q - W) ^ 2 := sq_nonneg (Q - W)
    have hsq3 : 0 ≤ (W - F) ^ 2 := sq_nonneg (W - F)
    have hFQ0 : (F - Q) ^ 2 = 0 := by linarith
    have hQW0 : (Q - W) ^ 2 = 0 := by linarith
    have hFQ : F - Q = 0 := sq_eq_zero_iff.mp hFQ0
    have hQW : Q - W = 0 := sq_eq_zero_iff.mp hQW0
    exact ⟨by omega, by omega⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨by nlinarith, by nlinarith, by nlinarith⟩

/--
Motor 3 (Mecanismo multiplicativo directo y positividad forzada de `F`):
Para `0 < Q` y `0 < W`, las dos desigualdades `Q^2 < F*W` y `W^2 < F*Q` fuerzan
simultáneamente `0 < F` y `Q * W < F^2` (refutando directamente `F^2 ≤ Q * W`).
-/
theorem mecanismo_multiplicativo_y_positividad_F
    (F Q W : ℤ) (hQ : 0 < Q) (hW : 0 < W)
    (hQ2FW : Q ^ 2 < F * W) (hW2FQ : W ^ 2 < F * Q) :
    0 < F ∧ Q * W < F ^ 2 := by
  have hQ2pos : 0 < Q ^ 2 := by positivity
  have hW2pos : 0 < W ^ 2 := by positivity
  have hFWpos : 0 < F * W := lt_trans hQ2pos hQ2FW
  have hFpos : 0 < F := pos_of_mul_pos_left hFWpos (le_of_lt hW)
  have hQWpos : 0 < Q * W := mul_pos hQ hW
  have h1 : Q ^ 2 * W ^ 2 < (F * W) * (F * Q) :=
    mul_lt_mul'' hQ2FW hW2FQ (le_of_lt hQ2pos) (le_of_lt hW2pos)
  have h2 : (Q * W) * (Q * W) < (Q * W) * F ^ 2 := by
    have hr1 : (Q * W) * (Q * W) = Q ^ 2 * W ^ 2 := by ring
    have hr2 : (Q * W) * F ^ 2 = (F * W) * (F * Q) := by ring
    linarith only [h1, hr1, hr2]
  exact ⟨hFpos, lt_of_mul_lt_mul_left h2 (le_of_lt hQWpos)⟩

/--
Motor 4 (Optimalidad del sistema: cualesquiera dos desigualdades estrictas sí son
satisfacibles, y el caso débil tiene soluciones diagonales positivas):
Testigos `(3, 4, 6)`, `(4, 6, 3)`, `(6, 3, 4)` y `(1, 1, 1)`.
-/
theorem optimalidad_y_testigos_teorema_591 :
    ((0 : ℤ) < 3 ∧ (0 : ℤ) < 4 ∧ (0 : ℤ) < 6 ∧ (3 : ℤ) ^ 2 < 4 * 6 ∧ (4 : ℤ) ^ 2 < 3 * 6) ∧
    ((0 : ℤ) < 4 ∧ (0 : ℤ) < 6 ∧ (0 : ℤ) < 3 ∧ (4 : ℤ) ^ 2 < 6 * 3 ∧ (3 : ℤ) ^ 2 < 4 * 6) ∧
    ((0 : ℤ) < 6 ∧ (0 : ℤ) < 3 ∧ (0 : ℤ) < 4 ∧ (3 : ℤ) ^ 2 < 6 * 4 ∧ (4 : ℤ) ^ 2 < 6 * 3) ∧
    ((0 : ℤ) < 1 ∧ (1 : ℤ) ^ 2 ≤ 1 * 1) := by
  omega

/--
Teorema Maestro integrado del Teorema #591 (`cierre_posI_mm_mp_c1`):
Reúne el extracto puro, la identidad de suma de cuadrados con cierre sin signo,
la caracterización diagonal del caso débil, el mecanismo multiplicativo y la optimalidad.
-/
theorem teorema_591_maestro :
    (∀ F Q W : ℤ, 0 < Q → 0 < W → F ^ 2 < Q * W → Q ^ 2 < F * W → W ^ 2 < F * Q → False) ∧
    (∀ F Q W : ℤ, F ^ 2 ≤ Q * W → Q ^ 2 ≤ F * W → W ^ 2 < F * Q → False) ∧
    (∀ F Q W : ℤ, (F ^ 2 ≤ Q * W ∧ Q ^ 2 ≤ F * W ∧ W ^ 2 ≤ F * Q) ↔ (F = Q ∧ Q = W)) ∧
    (∀ F Q W : ℤ, 0 < Q → 0 < W → Q ^ 2 < F * W → W ^ 2 < F * Q → 0 < F ∧ Q * W < F ^ 2) ∧
    (((3 : ℤ) ^ 2 < 4 * 6 ∧ (4 : ℤ) ^ 2 < 3 * 6) ∧ ((1 : ℤ) ^ 2 ≤ 1 * 1)) :=
  ⟨cierre_posI_mm_mp_c1,
   identidad_suma_cuadrados_y_cierre_sin_signo.2,
   caracterizacion_igualdad_ciclica_FQW,
   mecanismo_multiplicativo_y_positividad_F,
   ⟨⟨optimalidad_y_testigos_teorema_591.1.2.2.2.1, optimalidad_y_testigos_teorema_591.1.2.2.2.2⟩,
    optimalidad_y_testigos_teorema_591.2.2.2.2⟩⟩

#print axioms cierre_posI_mm_mp_c1
#print axioms identidad_suma_cuadrados_y_cierre_sin_signo
#print axioms caracterizacion_igualdad_ciclica_FQW
#print axioms mecanismo_multiplicativo_y_positividad_F
#print axioms optimalidad_y_testigos_teorema_591
#print axioms teorema_591_maestro

end CuadradosMagicos3x3.Teorema591
