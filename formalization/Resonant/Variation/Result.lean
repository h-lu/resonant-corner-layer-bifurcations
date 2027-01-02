module
public import Resonant.Variation.Scale

/-! Lemma 6.2, the variation assertion under the polynomial
holomorphic-disk bounds. -/
public noncomputable section
namespace Corner.Variation
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff NNReal Real ComplexConjugate
set_option autoImplicit false
variable {f : ℂ → ℂ} {x w : ℂ} {r R : ℝ}
variable {t a d h C : ℝ} {g : ℝ → ℂ} {F : ℝ → ℂ → ℂ}
variable {I : Set ℝ} {m : Line}
variable {ι : Type} {H : ℕ → ℝ} {S : ℕ → Set ℝ} {p b P₀ : ℝ}
    {μ : ℕ → ι → VarLevel} {M : ℕ → ι → VarMinimum}

lemma scales (hw : Setup H p b μ M S) (hn : NearOne S μ M) (k : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ i in atTop, ∀ j a, |a| < 1 → ∀ t ∈ S i,
      VariationBound (fun d => Complex.ofReal
        (iteratedDeriv k (realScale (μ i j d) (M i j d)) t)) a (C*(H i)^(-C)) := by
  have h₀ := hn (1/2) (by norm_num)
  have hnear : ∀ᶠ x in tail ι S, factors μ M x x.t ≠ 0 ∧ ‖(factors μ M x x.t)⁻¹‖ ≤ 2 := by
    apply tail_iff.mpr
    filter_upwards [h₀] with i hi j a ha t ht θ _
    exact near_bound (hi j a ha t ht)
  have hpol := family_inverse hw.factors_poly hw.down (hnear.mono fun _ h => h.1)
    (Growth.const (by norm_num : (0:ℝ) ≤ 2)) (hnear.mono fun _ h => h.2)
  have hs := hpol.mul hpol (poly_rules hw.down)
  obtain ⟨C,hC,hc⟩ := Polynomial.finish (hs.level k) hw.down
  refine ⟨C,hC,?_⟩
  filter_upwards [hc,hw.window,h₀] with i hi hwin hne j a ha t ht
  have ha' : (0:ℝ) ∈ angles := left_mem_Icc.mpr (by positivity)
  apply (hi j a ha t ht 0 ha').congr
  filter_upwards [(continuous_abs.continuousAt (x := a)).eventually (gt_mem_nhds ha)] with u hu
  exact (hwin j u hu).iter_scale (hne j u hu) k ht

end Corner.Variation

namespace Corner
open Set Filter Topology Variation
set_option autoImplicit false

theorem separationVariation {ι : Type} (H : ℕ → ℝ) (hh : Down H)
    (p b : ℝ) (hp : 0 < p) (hb : 0 < b)
    (μ : ℕ → ι → VarLevel) (m : ℕ → ι → VarMinimum)
    (h : AnalyticBounds H p b μ m) : ScaleVariations H p b μ m := by
  obtain ⟨q,hq,hw,hn⟩ := (selection hh h).exists
  filter_upwards [eventually_gt_atTop q] with P₀ hP
  have hsub := closed_sub hh hP
  refine ⟨hq.trans hP,fun i j a => realScale (μ i j a) (m i j a),?_,?_⟩
  · intro ε he
    obtain ⟨δ,hd,hclose⟩ := close_scale he
    filter_upwards [hsub,hw.window,hn δ hd,hn (1/2) (by norm_num)]
      with i hs hw hi hu j a ha t ht
    have ht' := hs t ht
    exact ⟨(hw j a ha).result ht' (hu j a ha t ht'),hclose _ (hi j a ha t ht')⟩
  · intro k
    obtain ⟨C,hC,hc⟩ := scales hw hn k
    refine ⟨C,hC,?_⟩
    filter_upwards [hsub,hc] with i hi hi' j a ha t ht
    exact hi' j a ha t (hi t ht)

end Corner
