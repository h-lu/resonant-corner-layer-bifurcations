module
public import Resonant.PhaseCount.Extrema

@[expose] public noncomputable section
namespace Corner.PhaseCount
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {N k n m j l i o : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G : ℝ → E k → E k}
    {a b c s t r A B C H ε δ η ρ p θ T : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
    {d : Data N} {f g : Field N} {U : Family N} {χ : ClusterChart N k}
variable {q : E k → ℝ} {i : Fin k} {j₀ : Fin 3} {P : PhaseEnergy}

def step (q : E k → ℝ) (t : ℝ) (x : E k) := x + t • (-gradient q x)

def rate (q : E k → ℝ) (p : ℝ × E k) :=
  fderiv ℝ q (step q p.1 p.2) (-gradient q p.2)

lemma step_zero : step q 0 x = x := by simp [step]

lemma Energy.grad (h : Energy q) : Continuous (gradient q) :=
  (InnerProductSpace.toDual ℝ (E k)).symm.continuous.comp
    (h.smooth.continuous_fderiv (by simp))

lemma Energy.motion (h : Energy q) : Continuous (Function.uncurry (step q)) := by
  have hg := h.grad
  unfold Function.uncurry step
  fun_prop

lemma Energy.rate_cont (h : Energy q) : Continuous (rate q) :=
  ((h.smooth.continuous_fderiv (by simp)).comp h.motion).clm_apply
    (h.grad.comp continuous_snd).neg

lemma Energy.derive (h : Energy q) (x : E k) (s : ℝ) :
    deriv (fun t => q (step q t x)) s = rate q (s,x) := by
  have hd : HasDerivAt (fun t => step q t x) (-gradient q x) s := by
    simpa only [step,one_smul] using ((hasDerivAt_id' s).smul_const (-gradient q x)).const_add x
  exact ((h.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hd).deriv

lemma Energy.decreases (h : Energy q) (hn : gradient q x ≠ 0) :
    ∀ᶠ p in 𝓝 ((0:ℝ),x), 0 < p.1 → q (step q p.1 p.2) < q p.2 := by
  have hl : rate q (0,x) < 0 := by
    change fderiv ℝ q (step q 0 x) (-gradient q x) < 0
    rw [step_zero,map_neg,← inner_gradient_left,real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hn))
  obtain ⟨D,hD,W,hW,he⟩ := mem_nhds_prod_iff.mp (h.rate_cont.continuousAt (gt_mem_nhds hl))
  obtain ⟨a,b,hab,h₁,h₂⟩ := exists_Icc_mem_subset_of_mem_nhds hD
  filter_upwards [prod_mem_nhds h₁ hW] with p hp ht
  have ha : StrictAntiOn (fun s => q (step q s p.2)) (Icc a b) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
      (h.smooth.continuous.comp (h.motion.comp (continuous_id.prodMk continuous_const))).continuousOn ?_
    intro s hs
    rw [h.derive]
    exact he (show (s,p.2) ∈ D ×ˢ W from ⟨h₂ (interior_subset hs),hp.2⟩)
  simpa only [step_zero] using ha (mem_of_mem_nhds h₁) hp.1 ht

lemma step_periodic (hp : lattice k q) (t : ℝ) : lattice k (fun x => q (step q t x)) := by
  intro i x
  dsimp only [step]
  rw [lift_periodic hp i, add_right_comm, hp i]

end Corner.PhaseCount
