module
public import Resonant.Slope.Chain

@[expose] public noncomputable section
namespace Corner.Slope
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}
open Outside Locality Away
variable {b c : ℝ} {S : Set (Data N)}

lemma fixed (hd : Geometry d) :
    ∃ C > 0, ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ f, Smooth d.closed f → ∀ b c, 0 < b → 0 < c →
      SupLE d f b → SpatialBound d.closed f 2 c →
      ∀ x ∈ d.closed, ‖fderiv ℝ f x‖ ≤ C*(b/r + r*c) := by
  choose K hK h using fun j : Fin N => Locality.slope hd (standard j)
  let M := ∑ j, (4+K j)
  have hM : 0 ≤ M := Finset.sum_nonneg fun j _ => by linarith [hK j]
  refine ⟨M+1,by positivity,?_⟩
  filter_upwards [eventually_all.mpr h,self_mem_nhdsWithin]
    with r hi hr f hf b c hb hc h₀ h₂ x hx
  change 0 < r at hr
  apply (clm_norm _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one : M ≤ M+1) (by positivity))
  unfold M
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [Real.norm_eq_abs]
  refine (hi j _ hf _ _ h₀ h₂ x hx).trans ?_
  have hp := hK j
  rw [mul_div_assoc]
  linarith [mul_pos hp (div_pos hb hr),mul_pos hr hc]

lemma moved (M : Patch d e Φ Ψ) (h : Smooth e.closed f) :
    Smooth d.closed (f ∘ Φ) := fun x hx =>
  (h _ (M.forward _ hx).2.1).comp x (M.forward _ hx).1

lemma through (M : Patch d e Φ Ψ) (he : Geometry e) (h : Smooth e.closed f) (hy : y ∈ e.closed) :
    ‖fderiv ℝ f y‖ ≤ ‖fderiv ℝ (f ∘ Φ) (Ψ y)‖ * ‖fderiv ℝ Ψ y‖ := by
  have hm := moved M h
  have h₀ := M.backward y hy
  have hh := Coast.derivative he hy (h _ hy)
    ((hm _ h₀.2.1).comp y h₀.1) (fun z hz => by
      simp only [Function.comp_apply,(M.backward z (subset_closure hz)).2.2])
  rw [hh,fderiv_comp _ ((hm _ h₀.2.1).differentiableAt (by simp))
    (h₀.1.differentiableAt (by simp))]
  exact ContinuousLinearMap.opNorm_comp_le ..

def ChartBound (d e : Data N) (Φ Ψ : E N → E N) (K : ℝ) :=
  (∀ x ∈ d.closed, ‖fderiv ℝ Φ x‖ ≤ K ∧ ‖iteratedFDeriv ℝ 2 Φ x‖ ≤ K) ∧
  ∀ y ∈ e.closed, ‖fderiv ℝ Ψ y‖ ≤ K

lemma charts (M : Motion atTop B d P Q) :
    ∃ K > 0, ∀ᶠ i in atTop, ChartBound d (B i) (P i) (Q i) K := by
  obtain ⟨A,hA,ha⟩ := Coast.bounded M.limit.compact
    (F := fun i x => ‖fderiv ℝ (P i) x‖) (by
      intro σ hσ X x hx _ ht
      exact ⟨_,((M.reindex hσ).direct (Eventually.of_forall hx) ht 1).diff.value.norm⟩)
  obtain ⟨B',hB,hb⟩ := Coast.bounded M.limit.compact
    (F := fun i x => ‖iteratedFDeriv ℝ 2 (P i) x‖) (by
      intro σ hσ X x hx _ ht
      exact ⟨_,(((M.reindex hσ).direct (Eventually.of_forall hx) ht 2).atOrder 2 le_rfl).norm⟩)
  obtain ⟨C,hC,hc⟩ := Coast.bounded M.limit.compact
    (F := fun i x => ‖fderiv ℝ (Q i) (P i x)‖) (by
      intro σ hσ X x hx _ ht
      exact ⟨_,((M.reindex hσ).inverse (Eventually.of_forall hx) ht 1).diff.value.norm⟩)
  refine ⟨A+B'+C,by positivity,?_⟩
  filter_upwards [ha,hb,hc] with i hi hj hk
  refine ⟨fun x hx => ⟨(hi _ hx).trans (by linarith),(hj _ hx).trans (by linarith)⟩,fun y hy => ?_⟩
  have he := (M.coord i).backward _ hy
  have hu := hk _ he.2.1
  rw [he.2.2] at hu
  exact hu.trans (by linarith)

end Corner.Slope
