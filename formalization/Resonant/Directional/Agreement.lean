module
public import Resonant.Directional.Oriented

@[expose] public noncomputable section
namespace Corner.Directional
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {N : ℕ} {B : Base N} {d : Data N} {U F : Family N} {χ : RealChart N}
  {φ ψ g : Field N} {u v w : X B} {i : ℕ} {h H a b δ r t x y μ L A₀ T p K β : ℝ}


open Corner.Germ
variable {c : ℝ}

def Uniqueness (B : Base N) (c : ℝ) :=
  ∀ s : ℝ, s ≠ 0 → ∀ A : Operator B, ‖s • A‖ < c → ∀ y : X B, ‖s⁻¹ • y‖ < c →
    ∀ b, y + A (y^2) = b → Quadratic.answer s A b = y

structure LocalTest (c : ℝ) (z : ScalarModel.Arg (X B)) : Prop where
  valid : ScalarModel.Valid z
  direct : (ScalarModel.form (X B)).Direct z
  op : ‖(ScalarModel.data z).1‖ < c
  wave : ‖ScalarModel.W z‖ < c

lemma local_test (B : Base N) (hc : 0 < c) :
    ∀ᶠ z in 𝓝 (0:ScalarModel.Arg (X B)), LocalTest (B := B) c z := by
  have ht := (ScalarModel.data_reg (A := X B)).continuous.continuousAt (x := 0)
  have hu := (ScalarModel.W_reg (A := X B)).continuousAt
  filter_upwards [ScalarModel.valid,(ScalarModel.form (X B)).direct ScalarModel.f_reg ScalarModel.f_axis,
    ht.fst.norm.eventually (gt_mem_nhds (by simpa [ScalarModel.data_zero] using hc)),
    hu.norm.eventually (gt_mem_nhds (by simpa [ScalarModel.W_zero] using hc))] with z hz hd ho hw
  exact ⟨hz,hd,ho,hw⟩

namespace Slice
variable (s : Slice B d U χ H L T t)
include s

lemma agree (hx : |x| ≤ H^T) (hu : Uniqueness B c) (hd : 0 < δ)
    (ht : LocalTest (B := B) c (parD B d U χ H δ t,x/δ^5))
    (hw : ‖(δ^4)⁻¹ • waveD B χ t x‖ < c) : matchWave B d U χ H δ t x := by
  have ho := ht.op
  have he : ScalarModel.data (parD B d U χ H δ t,x/δ^5) =
      Quadratic.input (δ^4) (opD B d U χ H t)
        (drive (opD B d U χ H t) (vecD B χ t) (errD B d U H t) x) :=
    ScalarModel.data_args (M := massD B χ t) (b := χ.b t) (l := pair B (vecD B χ t)) hd.ne'
  rw [he] at ho
  exact hu _ (pow_ne_zero _ hd.ne') _ ho _ hw _ (s.fixed hx).1

lemma height (hx : |x| ≤ H^T) (hd : 0 < δ)
    (ht : ScalarModel.Valid (parD B d U χ H δ t,x/δ^5))
    (hw : matchWave B d U χ H δ t x) :
    χ.M₃ d t * χ.G t x = (spanD B χ δ t)^2 * ScalarModel.f (parD B d U χ H δ t,x/δ^5) := by
  rw [← s.mass_eq,(s.fixed hx).2]
  unfold matchWave at hw
  rw [← hw]
  exact ScalarModel.scaled_height (d := δ) (M := massD B χ t) (b := χ.b t)
    (v := vecD B χ t) (T := opD B d U χ H t) (e := errD B d U H t) (x := x)
    (l := pair B (vecD B χ t)) hd.ne' s.positive.ne' (by rw [sq]; rfl) ht.wave

end Slice
end Corner.Directional
