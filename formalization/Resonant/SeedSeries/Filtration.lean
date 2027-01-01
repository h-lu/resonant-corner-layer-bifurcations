module
public import Resonant.SeedSeries.Push

@[expose] public noncomputable section
namespace Corner.SeedSeries
open Set Filter Topology Metric MeasureTheory
open scoped Classical ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {N n m k l i j : ℕ} {v : Normal} {R U : Family N} {a b c s r t h I : ℝ}
  {x y : E N} {f g u w χ : Line} {p q z : Field N} {O K : Set (E N)}
  {Y Z F G : E N → Line} {W : Coeff N}
open Shell ShellInvariant
variable {S T P : Field N → Prop} {J : Retraction v}
open NormalODE
variable {ρ : Field N}
variable {D : Built v (0 : Field N) R} {B : Built v (seed N k I χ) U}
  {H : Built v p U}

theorem Setup.split (h : Setup B D O) (hN : 2 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) (j : ℕ) : Split O k j (delta B D j) := by
  obtain ⟨J⟩ := retract hv
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    match j with
    | 0 => exact (Split.zero O k 0).congr (h.zero hN hk)
    | 1 => exact Split.linear (h.initial hN hk J)
    | j+2 =>
      have hn : 1 ≤ N := by omega
      have hm := (ih (j+1) (by omega)).mixed h.toPatch hn
      have hl := (ih j (by omega)).slow h.toPatch hn
      have hc := h.products hN hv (j+1) ih
      have he : Split O k (j+2) (next B D j) := (hm.add hl).sub hc
      exact (he.solve J).congr (solve_actual J (h.admits _) (h.step hN hk j))

lemma Setup.order (h : Setup B D O) (hN : 2 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) (j : ℕ) : Vanish O (k+1-j) (delta B D j) :=
  (h.split hN hv hk j).total h.toPatch (by omega)

lemma Setup.high (h : Setup B D O) (hN : 2 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) (j : ℕ) : Vanish O (k+1-j) (interaction B D j) := by
  have hr := SeedSeries.base hN hv h.toPatch D h.base
  have he := h.order hN hv hk
  apply Span.sum
  intro i hi
  have ht := Finset.mem_range.mp hi
  apply Span.add
  · apply Span.add
    · exact Tier.drop (Tier.radial_right (he (i+1)) (hr (j-i)) h.free) h.toPatch h.free (by omega)
    exact Tier.drop (Tier.radial_left (hr (i+1)) (he (j-i)) h.free) h.toPatch h.free (by omega)
  exact Tier.drop ((he (i+1)).prod (he (j-i))) h.toPatch h.free (by omega)

lemma Setup.angular (h : Setup B D O) (hN : 3 ≤ N) (hv : Calibrated v)
    (hk : SeedOK v N k I χ) (j : ℕ) :
    ∃ Z, Vanish O (2*k+2-j) (delta B D j - Z) ∧
      ∀ y ∈ sphere N, ∀ r : ℝ, 0 < r → r • y ∈ O → ∀ s,
        Z (r • y) s = quadrupole y * Z (r • pole N) s := by
  obtain ⟨Z,hZ,he⟩ := h.split (by omega) hv hk j
  exact ⟨Z,he,fun _ hy _ hr ht s => hZ.ray hN h.toPatch hy hr ht s⟩

end Corner.SeedSeries
