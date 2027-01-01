module
public import Resonant.SingularPatch.Count

@[expose] public noncomputable section
namespace Corner.SingularPatch
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
open Module Reduce
open PhaseIndex (Sym index nullity)
open RootMotion
variable {M : ℕ} {C₀ : ℝ} {V : ℝ × E k → Field N} {v : Normal}

def side (t : ℝ) := decide (t < 0)

lemma sides {q : ℝ → ℝ} (hr : 0 < r)
    (hc : ∀ x : ℝ, |x| < r → ContinuousAt q x)
    (hn : iteratedDeriv 2 q 0 ≠ 0) :
    ∃ δ > (0:ℝ), ∀ a b : ℝ, |a| < δ → |b| < δ → q a = q b → side a = side b → a = b := by
  rw [iteratedDeriv_succ,iteratedDeriv_one] at hn
  have he : ∀ᶠ z in 𝓝[≠] (0:ℝ), deriv q z ≠ 0 :=
    (differentiableAt_of_deriv_ne_zero hn).hasDerivAt.eventually_ne hn
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp he)
  have hh (a b : ℝ) (ha : |a| < min r δ) (hb : |b| < min r δ)
      (hq : q a = q b) (hs : side a = side b) (hab : a < b) : False := by
    have hl {x : ℝ} (hx : x ∈ Icc a b) : |x| < min r δ :=
      abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le hx.1,hx.2.trans_lt (abs_lt.mp hb).2⟩
    obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_zero hab
      (fun x hx => (hc x (lt_min_iff.mp (hl hx)).1).continuousWithinAt) hq
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp [side,hx.1,hx.2.not_gt] at hs
    exact h (y := x) (by simpa [Real.dist_eq] using (lt_min_iff.mp (hl (Ioo_subset_Icc_self hx))).2)
      hx0 hx'
  refine ⟨min r δ,lt_min hr hδ,fun a b ha hb hq hs => ?_⟩
  exact le_antisymm (le_of_not_gt (hh b a hb ha hq.symm hs.symm)) (le_of_not_gt (hh a b ha hb hq hs))

def distinguishes (d : Data N) (f ψ : Field N) (H ε δ : ℝ) :=
  ∀ h : ℝ, |h-H| < ε → ∀ u, Solves d h u → Close d 2 ε u f →
    |Pairing d ψ (u-f)| < δ → ∀ w, Solves d h w → Close d 2 ε w f →
    |Pairing d ψ (w-f)| < δ →
    side (Pairing d ψ (u-f)) = side (Pairing d ψ (w-f)) → Same d u w

lemma binary (ho : IsOpen d.Ω) (hf : Fold d H f) :
    ∃ ψ, ClassicalField d ψ ∧ ∃ ε > 0, ∃ δ > 0, distinguishes d f ψ H ε δ := by
  obtain ⟨_,_,ψ,hψ,h₁,h₂,a,μ,w,r,hr,ε,hε,n,_,_,_,_,_,he,_,hw,hi⟩ := hf
  have hn : iteratedDeriv 2 (fun t => a t ^ 3) 0 ≠ 0 := by
    rw [he]
    exact div_ne_zero (mul_ne_zero (by norm_num) h₁) h₂
  obtain ⟨δ,hδ,hd⟩ := sides hr (fun t ht => (hw t ht).1.continuousAt.pow 3) hn
  refine ⟨ψ,hψ.1,ε,hε,δ,hδ,?_⟩
  intro h hh
  have hm (u : Field N) (hu : Solves d h u) (hc : Close d 2 ε u f) :
      a (Pairing d ψ (u-f)) = h ∧ Same d (w (Pairing d ψ (u-f))) u := by
    obtain ⟨t,⟨ht,ha,hu⟩,_⟩ := hi h u hu hh hc
    have hp : Pairing d ψ (u-f) = t := by
      refine Eq.trans ?_ (hw t ht).2.2.2.2.1
      apply setIntegral_congr_fun ho.measurableSet
      intro x hx
      simp [hu (subset_closure hx)]
    rw [hp]
    exact ⟨ha,hu⟩
  intro u hu hc hd₁ v hv hc' hd₂ hs
  obtain ⟨ha,hua⟩ := hm u hu hc
  obtain ⟨hb,hvb⟩ := hm v hv hc'
  rw [hd _ _ hd₁ hd₂ (congrArg (fun z : ℝ => z^3) (ha.trans hb.symm)) hs] at hua
  exact EqOn.trans (EqOn.symm hua) hvb

end Corner.SingularPatch
