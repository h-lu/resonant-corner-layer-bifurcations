module
public import Resonant.Drift.Bound

@[expose] public noncomputable section
namespace Corner.Drift
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce RankOne Directional Control
variable {N : ℕ} {d : Data N} {D K : Set (E N)} {v : Normal} {U V V₀ : Family N}
  {x y z : E N} {ψ f g φ : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {i k n j : ℕ} {m : ℤ}
  {W Y B₀ : Coeff N} {F G Z₀ : E N → Line} 
  {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ T₀ pwr : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {u : Field N} {r₀ r₁ : Controls}
  {B : Base N} {u₀ v₀ w₀ a₀ b₀ z₀ : X B} {Φ : RealChart N}
  {T : Outside.Collar B.d} {M : Annulus.Frame B.d D ρ}
open Isolate Corner.Complement
variable {Z₁ V₁ : ℝ → X B} {μ : Line} {f₀ g₀ : X B}

open PulsePrep FiniteMean

lemma mean_diff (hd : Geometry d) (hm : ClassicalField d ψ) (hn : Pairing d ψ ψ = 1)
    (hf : ContinuousOn f d.closed) (hg : ContinuousOn g d.closed)
    (hc : ∀ x ∈ d.closed, |f x - g x| * ψ x^2 ≤ a*ψ x^2 + b) :
    |meanSq d f ψ - meanSq d g ψ| ≤ a + b*volume.real d.Ω := by
  have ha := (mass_int hd hm).const_mul a
  have hb := Counting.int hd (show ContinuousOn (fun _ => b) d.closed from continuousOn_const)
  rw [meanSq,meanSq,← integral_sub (sq_int hd hm hf) (sq_int hd hm hg),← Real.norm_eq_abs]
  refine le_trans (norm_integral_le_of_norm_le (ha.add hb) ?_) ?_
  · filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
    rw [Real.norm_eq_abs,← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg (ψ x))]
    exact hc _ (subset_closure hx)
  simp only [Pi.add_apply]
  rw [integral_add ha hb,integral_const_mul,setIntegral_const]
  unfold Pairing at hn
  simp only [sq,hn,smul_eq_mul,mul_one,mul_comm b,le_refl]

lemma change (hs : Annulus.Start d U H l Ψ L γ) (hv : Calibrated v) (hd : Geometry d)
    (hl : Label d D) (hu : Reference v d D U) (hw : Reference v d D V) :
    ∃ C > 0, ∀ᶠ i in atTop,
      |meanSq d (rate d V (H i)) (Ψ i) - meanSq d (rate d U (H i)) (Ψ i)| ≤ C*H i := by
  obtain ⟨a,ha,h₁⟩ := global hd hw.2.2.1
  obtain ⟨b,hb,h₂⟩ := global hd hu.2.2.1
  obtain ⟨_,hm⟩ := hs.wave hv hd hl hu
  have he := center_limit hs.down
  refine ⟨3+(a+b)*volume.real d.Ω,by positivity,?_⟩
  filter_upwards [he.eventually h₁,he.eventually h₂,he.eventually (core hv hd hl hw hu 1),
    he.eventually (Virial.regular hd hw.1),he.eventually (Virial.regular hd hu.1),
    hm.tail 1,hs.mode] with i hi hj hk hw' hu' ht hf
  have hp := hs.down.1 i
  refine le_trans (mean_diff (a := 3*H i) (b := (a+b)*H i) hd hf.1.1 hf.1.2.1
    (rate_cont hw') (rate_cont hu') ?_) (by exact le_of_eq (by ring))
  intro x hx
  by_cases he : x ∈ Locality.coreTube d D (H i)
  · simpa only [pow_one] using (mul_le_mul_of_nonneg_right (hk _ hx he)
      (sq_nonneg (Ψ i x))).trans (le_add_of_nonneg_right
        (show 0 ≤ (a+b)*H i by positivity))
  have h₀ : |Ψ i x| ≤ H i := by
    simpa only [Real.rpow_one] using! ht x ⟨hx,he⟩
  refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
  rw [← sq_abs]
  refine (mul_le_mul ((abs_sub ..).trans (add_le_add (hi x hx) (hj x hx)))
    (pow_le_pow_left₀ (abs_nonneg _) h₀ 2) (by positivity) (by positivity)).trans_eq ?_
  field_simp



lemma at_zero (s₀ : Charts B p A₀ Ξ γ T₀ pwr) (hh : Down p.H) :
    ∀ᶠ i in atTop, ∀ r, Box r → near B (p.dataAt B.d r) (adjusted p B.d A₀ i r)
      (Ξ i r).toRealChart (p.H i) p.L T₀ := by
  filter_upwards [open_slices s₀ hh] with i hi r hr
  simpa only [move_zero] using (hi r r hr hr).self_of_nhds

lemma cont_rep (he : Realizes B f u₀) : ContinuousOn f B.d.closed := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact u₀.continuous.congr fun x => (he x).symm


end Corner.Drift
