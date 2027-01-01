module
public import Resonant.Coast.Fixed

@[expose] public noncomputable section
namespace Corner.Coast
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open RefBuild Mobile
variable {Φ Ψ : E N → E N} {B : ℕ → Data N} {P Q : ℕ → E N → E N} {X Y : ℕ → E N}

lemma edge_map (M : Patch d e Φ Ψ) (hd : Geometry d) (he : Geometry e)
    (hx : x ∈ frontier d.Ω) : Φ x ∈ frontier e.Ω := by
  obtain ⟨_,hm,hi⟩ := M.forward x (frontier_subset_closure hx)
  rw [he.isOpen.frontier_eq]
  refine ⟨hm,fun h => ?_⟩
  exact (hd.isOpen.frontier_eq ▸ hx : x ∈ d.closed \ d.Ω).2 (hi ▸ M.invMaps h)

lemma derivative {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {F G : E N → X}
    (hd : Geometry d) (hx : x ∈ d.closed) (hf : ContDiffAt ℝ ∞ F x)
    (hg : ContDiffAt ℝ ∞ G x) (h : ∀ y ∈ d.Ω, F y = G y) :
    fderiv ℝ F x = fderiv ℝ G x := by
  have he := on_closure hd hx hf hg (eventually_mem_nhdsWithin.mono h) 1
  apply ContinuousLinearMap.ext
  intro v
  have hi := congrArg (fun A => A (fun _ : Fin 1 => v)) he
  simpa only [iteratedFDeriv_one_apply] using hi

lemma local_fixed (hf : ContDiffAt ℝ ∞ Φ x) (he : Φ x = x)
    (hi : fderiv ℝ Φ x = ContinuousLinearMap.id ℝ (E N)) :
    ∀ᶠ y in 𝓝 x, Φ (Φ y) = Φ y → Φ y = y := by
  have ht := hf.hasStrictFDerivAt (hf.differentiableAt (by simp)).hasFDerivAt (by simp)
  rw [hi] at ht
  have h₀ : Tendsto Φ (𝓝 x) (𝓝 x) := by simpa only [he] using hf.continuousAt.tendsto
  filter_upwards [(h₀.prodMk_nhds tendsto_id).eventually
    (ht.isLittleO.def (by norm_num : (0:ℝ) < 1/2))] with y hy hh
  change ‖Φ (Φ y) - Φ y - (Φ y - y)‖ ≤ 1/2*‖Φ y - y‖ at hy
  rw [hh,sub_self,zero_sub,norm_neg] at hy
  exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (Φ y-y)]))

lemma local_domain (M : Patch d e Φ Ψ) (hd : Geometry d) (hx : x ∈ d.closed) :
    ∀ᶠ y in 𝓝 x, y ∈ d.Ω ↔ Φ y ∈ e.Ω := by
  obtain ⟨h₁,h₂,h₃⟩ := M.forward x hx
  have hh := ((M.backward _ h₂).1.comp x h₁)
  have he := derivative hd hx hh contDiffAt_id (fun y hy => (M.forward y (subset_closure hy)).2.2)
  rw [fderiv_id] at he
  filter_upwards [local_fixed hh h₃ he] with y hy
  refine ⟨fun h => M.maps h,fun h => ?_⟩
  have h₀ : Ψ (Φ y) = y := hy (M.forward _ (subset_closure (M.invMaps h))).2.2
  exact h₀ ▸ M.invMaps h

lemma pull_defining (M : Patch d e Φ Ψ) (hd : Geometry d) (he : Geometry e)
    (hq : Defining d q) : Defining e (q ∘ Ψ) := by
  have hh : Smooth e.closed (q ∘ Ψ) := fun y hy => (hq.smooth _ (M.backward _ hy).2.1).comp y
    (M.backward _ hy).1
  refine ⟨hh,fun _ hy => hq.negative _ (M.invMaps hy),?_⟩
  intro y hy
  have hy' := frontier_subset_closure hy
  have hx := edge_map M.symm he hd hy
  have hx' := frontier_subset_closure hx
  obtain ⟨hs,_,hi⟩ := M.backward _ hy'
  have ht := hq.edge _ hx
  refine ⟨(hh y hy').differentiableAt (by simp),ht.zero,?_,?_⟩
  · have hp := (M.forward _ hx').1
    have hb : ContDiffAt ℝ ∞ (q ∘ Ψ) (Φ (Ψ y)) := by rw [hi]; exact hh _ hy'
    have hu := derivative hd hx' (hb.comp _ hp) (hq.smooth _ hx') (by
      intro z hz
      simp only [Function.comp_apply,(M.forward z (subset_closure hz)).2.2])
    rw [fderiv_comp _ (hb.differentiableAt (by simp)) (hp.differentiableAt (by simp)),hi] at hu
    intro h
    have hn := grad_dir_pos ht.nz
    rw [← hu,ContinuousLinearMap.comp_apply,← inner_gradient_left,h,inner_zero_left] at hn
    exact lt_irrefl _ hn
  filter_upwards [local_domain M.symm he hy',hs.continuousAt.eventually ht.sign] with z hz hz'
  exact hz.trans hz'

end Corner.Coast
