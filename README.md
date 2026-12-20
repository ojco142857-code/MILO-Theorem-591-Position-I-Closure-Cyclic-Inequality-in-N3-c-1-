# Teorema #591 de MILO — Cierre de Posición I `(-1, -1)` con `(\varepsilon_p, \omega_p) = (-1, +1)` en `c = 1` (`cierre_posI_mm_mp_c1`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia ([cuadradosmagicos3x3.com](https://cuadradosmagicos3x3.com/))  
**Fecha / Date:** 19 de diciembre de 2026 (hora local de Honda, Tolima)  
**Ubicación en MILO / Location in MILO:** Índice Maestro `#591`, Sección `8.10`, fuente original `FORMAL_N3/AuditoriaSeccion8_10.lean` (líneas 62--80)  
**Verificación formal / Formal verification:** Lean 4.36.0 + Mathlib (`0 sorry`, `0 sorryAx`, sin `native_decide`, únicamente axiomas estándar) + verificación simbólica y aritmética exacta en SymPy.

---

## Español

### Descripción científica

El **Teorema `#591` de MILO** (`cierre_posI_mm_mp_c1`) cierra de manera incondicional la rama de Posición I $(-1, -1)$ con $(\varepsilon_p, \omega_p) = (-1, +1)$ en la configuración $c = 1$ de la Sección 8.10 del Nivel 3 ($N_3$), dentro del proyecto MILO sobre cuadrados mágicos $3\times 3$ de nueve cuadrados perfectos estrictamente positivos ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, ocho sumas mágicas iguales y primitividad).

El teorema demuestra que para cualesquiera enteros $F, Q, W \in \mathbb{Z}$ con $0 < Q$ y $0 < W$, el sistema cíclico de tres desigualdades cuadráticas estrictas
$$F^2 < Q W, \qquad Q^2 < F W, \qquad W^2 < F Q$$
es incompatible (`False`).

Además del extracto puro `cierre_posI_mm_mp_c1`, el archivo verificado `Teorema591CierrePosIMMMPC1Verificado.lean` formaliza cuatro motores estructurales y un teorema maestro que fortalecen y caracterizan por completo el sistema:

- **Motor 1 (`identidad_suma_cuadrados_y_cierre_sin_signo`):** establece la identidad polinomial exacta
  $$2\bigl((F^2 - QW) + (Q^2 - FW) + (W^2 - FQ)\bigr) = (F - Q)^2 + (Q - W)^2 + (W - F)^2,$$
  de la cual se sigue el cierre incondicional **sin asumir $0 < Q$ ni $0 < W$**, bastando incluso dos desigualdades débiles y una estricta ($F^2 \le QW$, $Q^2 \le FW$, $W^2 < FQ$).
- **Motor 2 (`caracterizacion_igualdad_ciclica_FQW`):** caracteriza exactamente el sistema débil en $\mathbb{Z}^3$:
  $$(F^2 \le QW \land Q^2 \le FW \land W^2 \le FQ) \iff (F = Q \land Q = W).$$
- **Motor 3 (`mecanismo_multiplicativo_y_positividad_F`):** formaliza el mecanismo multiplicativo de la prueba original: para $0 < Q, W$, las dos desigualdades $Q^2 < FW$ y $W^2 < FQ$ fuerzan simultáneamente $0 < F$ y $QW < F^2$.
- **Motor 4 (`optimalidad_y_testigos_teorema_591`):** certifica mediante los testigos enteros $(3, 4, 6)$, $(4, 6, 3)$, $(6, 3, 4)$ y $(1, 1, 1)$ que cualesquiera dos desigualdades estrictas sí son satisfacibles y que la diagonal $(t, t, t)$ satisface el sistema débil.
- **Teorema Maestro (`teorema_591_maestro`):** integración formal completa de todos los motores.

### Delimitación honesta del alcance

Este paquete certifica de forma incondicional el cierre de la rama Posición I $(-1, -1)$ con $(\varepsilon_p, \omega_p) = (-1, +1)$ en $c = 1$ (Sección 8.10), su refinamiento sin hipótesis de signo y la caracterización completa del sistema cíclico en $\mathbb{Z}^3$. No cierra por sí solo la totalidad de $N_3$ ni resuelve el problema abierto $9/9$ estrictamente positivo para centros con $\omega(E) \ge 4$.

### Contenido del paquete (12 archivos)

1. `Articulo_Cientifico_Teorema_591.pdf` — Artículo científico compilado en PDF (A4, márgenes exactos de `2.5 cm`).
2. `Articulo_Cientifico_Teorema_591.tex` — Fuente LaTeX del artículo científico.
3. `Demostracion_Completa_Teorema_591.pdf` — Demostración completa autocontenida en PDF (A4, márgenes exactos de `2.5 cm`).
4. `Demostracion_Completa_Teorema_591.tex` — Fuente LaTeX de la demostración completa.
5. `README.md` — Documentación científica bilingüe (este archivo).
6. `Teorema591CierrePosIMMMPC1.lean` — Extracto puro en Lean 4 del Teorema `#591`.
7. `Teorema591CierrePosIMMMPC1Verificado.lean` — Objetivo Lake con los cuatro motores estructurales y el Teorema Maestro.
8. `VERIFICACION_FINAL_LEAN.txt` — Acta de verificación formal y auditoría de axiomas.
9. `verificacion_lean_registro.txt` — Registro literal de la compilación serial en Lean 4.36.0.
10. `lakefile.lean` — Configuración del paquete Lake `Teorema591CierrePosIMMMPC1`.
11. `lake-manifest.json` — Manifiesto de dependencias fijado a Mathlib `v4.36.0`.
12. `lean-toolchain` — Cadena de herramientas `leanprover/lean4:v4.36.0`.

---

## English

### Scientific Overview

**Theorem `#591` of MILO** (`cierre_posI_mm_mp_c1`) unconditionally closes the Position I $(-1, -1)$ branch with $(\varepsilon_p, \omega_p) = (-1, +1)$ in configuration $c = 1$ (Section 8.10 of Level 3) within MILO's strictly positive $3\times 3$ magic square of squares investigation ($+z^2 > 0$, $z \in \mathbb{Z}_{>0}$, eight equal magic sums, and primitivity): for integers $F, Q, W$ with $0 < Q$ and $0 < W$, the cyclic inequalities $F^2 < QW$, $Q^2 < FW$, and $W^2 < FQ$ are incompatible.

The verified module `Teorema591CierrePosIMMMPC1Verificado.lean` strengthens the theorem via the exact sum-of-squares identity $2((F^2 - QW) + (Q^2 - FW) + (W^2 - FQ)) = (F - Q)^2 + (Q - W)^2 + (W - F)^2$, closing the system without sign hypotheses, characterizing the weak cyclic system as the exact diagonal $F = Q = W$, isolating the multiplicative mechanism ($Q^2 < FW \land W^2 < FQ \implies 0 < F \land QW < F^2$), and exhibiting optimality witnesses.

### Honest Scope Delimitation

This package unconditionally certifies Theorem `#591` and its four structural engines in Section 8.10. It does not by itself close $N_3$ globally or resolve the general strictly positive $9/9$ problem for centers with $\omega(E) \ge 4$.

### Verification

- **Lean 4.36.0 + Mathlib:** serial compilation (`LEAN_NUM_THREADS=1`, `-j 1`), `EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0` errors, `0` warnings, `0 sorry`, `0 sorryAx`, no `native_decide`, standard axioms only (`[propext, Classical.choice, Quot.sound]`).
- **SymPy:** exact symbolic and arithmetic verification (`PRUEBAS/verificar_teorema_591_sympy.py`, `TEOREMA_591_SYMPY_OK`, 29 791 triples checked in $[-15, 15]^3$).
