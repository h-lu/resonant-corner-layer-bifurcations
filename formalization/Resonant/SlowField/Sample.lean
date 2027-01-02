module
public import Resonant.SlowField.Log

@[expose] public noncomputable section
namespace Corner.SlowField
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Away Mixed
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip (Block)
open ShapeODE (Growing Profile Sector)
open ShapePeel (sample)
open SlowEnergy (root_pos root_zero root_power delta Thin)
open SlowEnergy renaming root → tenth
open FlatForm (wt)
open WaveBounds (orders eventually_orders)
variable {v : Normal} {P : Revolution} {B : Block v P} {S : Scale} {M : Cylinder}
  {I : Set ℝ} {i j : Axis} {n m k l : ℕ} {F : Profile} {d : ℤ}
  {A : ℕ → Profile} {Z : ShapePencil.Entries} {ρ z h x C ε t : ℝ}
  {ι : Type} {R : Regime ι} {p : ι → Plane} {a w : ι → ℝ}

def partialSum (A : ℕ → Profile) (n : ℕ) (ρ h z x : ℝ) := sample A n (ρ,h) (z,x)

lemma partial_zero (A : ℕ → Profile) (ρ h z : ℝ) :
    partialSum A 0 ρ h z = 0 := by
  funext x
  rw [partialSum,ShapePeel.sample_zero]
  rfl

lemma partial_add (A : ℕ → Profile) (n : ℕ) (ρ h z : ℝ) :
    partialSum A (n+1) ρ h z =
      partialSum A n ρ h z + (fun x => h^n * A n (ρ,x) z) := by
  funext x
  rw [partialSum,ShapePeel.sample_more]
  rfl

lemma smooth (hA : ∀ i, ShapePeel.Symbolic I (A i)) 
    (hr : ρ ∈ I) (n : ℕ) (z : ℝ) :
    ContDiff ℝ ∞ (partialSum A n ρ h z) := by
  induction n with
  | zero => rw [partial_zero]; exact contDiff_const
  | succ n ih =>
    obtain ⟨_,hn⟩ := hA n
    rw [partial_add]
    exact ih.add (contDiff_const.mul (ShapeAngle.slice (hn.smooth_at z) hr))

lemma partial_bound (hA : ∀ i, ShapePeel.Symbolic I (A i)) (ho : IsOpen I)
    (hr : ρ ∈ I) (k n : ℕ) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ z : ℝ, |z| ≤ 2*Rlog h → ∀ x,
      tenth h * |iteratedDeriv k (partialSum A n ρ h z) x| ≤ ε := by
  induction n generalizing ε with
  | zero =>
    filter_upwards with h z _ x
    simp [partial_zero,hε.le]
  | succ n ih =>
    filter_upwards [ih (half_pos hε),term (hA n) ho hr k (half_pos hε),
      Ioc_mem_nhdsGT one_pos] with h he ht hh z hz x
    have hp := root_pos hh.1
    obtain ⟨_,hn⟩ := hA n
    have hd : ContDiff ℝ ∞ (fun x => h^n*A n (ρ,x) z) :=
      contDiff_const.mul (ShapeAngle.slice (hn.smooth_at z) hr)
    rw [partial_add,iteratedDeriv_add ((smooth hA hr n z).contDiffAt.of_le (by simp))
      (hd.contDiffAt.of_le (by simp)),iteratedDeriv_const_mul_field]
    apply (mul_le_mul_of_nonneg_left (abs_add_le ..) hp.le).trans
    rw [mul_add,abs_mul,abs_of_nonneg (pow_nonneg hh.1.le _)]
    have hb := mul_le_of_le_one_left (abs_nonneg (iteratedDeriv k (fun x => A n (ρ,x) z) x))
      (pow_le_one₀ hh.1.le hh.2 (n := n))
    exact (add_le_add (he _ hz x) ((mul_le_mul_of_nonneg_left hb hp.le).trans
      (ht _ hz x))).trans_eq (add_halves ε)

end Corner.SlowField
