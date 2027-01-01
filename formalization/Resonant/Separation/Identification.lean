module
public import Resonant.Separation.Radius
public import Resonant.Separation.Waves

@[expose] public noncomputable section
namespace Corner.Separation
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
variable {ι : Type} {R : Regime ι} {n k : ℕ}
  {N : ℕ} {B : Base N} {U : Family N} {χ : RealChart N} {f : ι → RealPath N}
  {H t h K T β p L A₀ δ : ℝ}
open Directional Corner.Germ
variable {P W : ℝ}

def legal (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K L : ℝ)
    (z : ι × ℝ) (x : ℝ) :=
  let g := f z.1
  matchWave B (g.data 0) (g.ref 0) (g.graph 0) (R.h z.1) (R.h z.1^K) z.2 x ∧
    ‖waves B f z.1 0 (z.2,x)‖ < R.h z.1^L / 8

lemma reindex (R : Regime ι) (p : ℝ) :
    Tendsto id (narrow (narrow R)).l (narrow (during R p)).l := by
  intro S hs
  apply narrow_iff.mpr
  have h : ∀ᶠ z in (narrow (during R p)).l, z ∈ S := hs
  filter_upwards [narrow_iff.mp h] with W hw
  exact boxes_iff.mpr ((shrink R p).eventually (boxes_iff.mp hw))

def height (f : ι → RealPath N) (z : ι × ℝ) (x : ℝ) :=
  ((f z.1).graph 0).M₃ ((f z.1).data 0) z.2 * ((f z.1).graph 0).G z.2 x

lemma Source.tight (s : Source B R L A₀ T p f) (hc : ControlAt B R f K) :
    ∀ᶠ z in (narrow (narrow R)).l, legal B R f K L z.1 z.2 ∧
      height f z.1 z.2 = (start (spans B R f K) z.1)^2 *
        ScalarModel.f (start (pars B R f K) z.1,z.2 / (R.h z.1.1^K)^5) := by
  obtain ⟨c,hc',hu⟩ := Quadratic.uniqueness (𝕜 := ℝ) (A := X B)
  let S := narrow (narrow R)
  have hw : Cost S true (amplitudePath B f) := RankOne.pull s.wave_flat (reindex R p) (fun _ => rfl)
  have ht : ∀ᶠ z in (during R p).l, Slice B ((f z.1).data 0)
      ((f z.1).ref 0) ((f z.1).graph 0) (R.h z.1) L T z.2 :=
    over_iff.mpr (s.slices.mono fun _ hi => hi.self_of_nhds)
  have hs := (shrink_fst (narrow R)).eventually ((shrink R p).eventually ht)
  have ha := flat_zero (hw.smul (poly_inv_pow (inv_power S K) 4))
  filter_upwards [hs,S.pos,narrow_var (narrow R) T,
    (Morse.Rates.direct_zero hc).eventually (local_test B hc'),
    ha.norm.eventually (gt_mem_nhds (by simpa using hc')),
    Isolate.small hw L (show (0:ℝ) < 1/8 by norm_num)] with z hz hp hx htest hs hl
  have hδ := Real.rpow_pos_of_pos hp K
  have he := hz.agree hx hu hδ htest hs
  rw [one_div,inv_mul_eq_div] at hl
  exact ⟨⟨he,hl⟩,hz.height hx hδ htest.valid he⟩
def Recognized (B : Base N) (R : Regime ι) (f : ι → RealPath N) (K W L P : ℝ) :=
  ∀ᶠ i in R.l, ∀ t ∈ times R P i,
    (∀ x, |x| ≤ R.h i^W → legal B R f K L (i,t) x) ∧
    (ScalarModel.form (X B)).Strip (pars B R f K i 0 t) ((R.h i ^ K)^5)
      (spans B R f K i 0 t) (R.h i^W) (height f (i,t))

lemma Source.recognized (s : Source B R L A₀ T p f) (hc : ControlAt B R f K) :
    ∀ᶠ W : ℝ in atTop, ∀ᶠ P : ℝ in atTop, Recognized B R f K W L P := by
  have he := s.tight hc
  have hd := Morse.Rates.strips hc ScalarModel.f_reg ScalarModel.f_axis
    (g := height f) (he.mono fun _ h => h.2)
  filter_upwards [narrow_iff.mp (he.mono fun _ h => h.1),hd] with W hw ht
  exact (opens ((boxes_iff.mp hw).and ht)).mono fun _ hi => over_iff.mp hi
end Corner.Separation
