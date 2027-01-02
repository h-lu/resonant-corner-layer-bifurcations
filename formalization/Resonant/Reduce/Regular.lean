module
public import Resonant.Reduce.Parametric

@[expose] public noncomputable section
namespace Corner.Reduce
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear Folds
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N k m : ℕ} {B : Base N} {x y : E N} {f g φ : Field N} {u v w z p q : X B}
    {h a b c μ : ℝ} {U : Family N}



lemma smooth_parameter (hg : Smooth B.d.closed g)
    {W : ℝ → X B} (he : ∀ᶠ t in 𝓝 h, 0 < t ∧ ContDiffAt ℝ ∞ W t ∧
      eqn (t^3) (W t) (restricted B hg) = 0) :
    ∃ V : Family N, ∀ᶠ t in 𝓝 h, (∀ x : B.d.closed, V t x = W t x) ∧
      Solves (B.d.perturb g) t (V t) ∧
      ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry V) (t,x) := by
  let s := fun t => t + h
  have hs : ContDiff ℝ ∞ s := contDiff_id.add contDiff_const
  have h0 : s 0 = h := zero_add h
  have ht : Tendsto s (𝓝 0) (𝓝 h) := h0 ▸ hs.continuous.continuousAt
  obtain ⟨r,hr,hI⟩ := Metric.mem_nhds_iff.mp (ht.eventually he)
  let I : Opens ℝ := ⟨ball 0 r,isOpen_ball⟩
  have hu : ∀ n, Up.Curve I B n (W ∘ s) := Up.curve_equation hg (l := fun t => s t ^ 3)
    (hs.pow 3).contDiffOn (fun t ht => pow_pos (hI ht).1 _)
    (fun t ht => ((hI ht).2.1.comp t hs.contDiffAt).contDiffWithinAt)
    (fun _ ht => (hI ht).2.2)
  obtain ⟨Y,hY,h'⟩ := Up.represent_curve hu (show (0:ℝ) ∈ I from mem_ball_self hr)
  let V := fun t => Y (t-h)
  have hk : Tendsto (fun t => t-h) (𝓝 h) (𝓝 0) := by
    simpa only [sub_self,id_eq] using! (tendsto_id (α := ℝ) (x := 𝓝 h)).sub_const h
  refine ⟨V,?_⟩
  filter_upwards [hk.eventually hY,hk.eventually h',he] with t hy hd ht
  have hw : ∀ x : B.d.closed, V t x = W t x := by simpa [V,s] using hy
  have hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry V) (t,x) :=
    fun x hx => (hd x hx).comp (f := fun z : ℝ × E N => (z.1-h,z.2)) (t,x)
      ((contDiffAt_fst.sub contDiffAt_const).prodMk contDiffAt_snd)
  refine ⟨hw,solution_of_eqn hg ht.1 ht.2.2 hw ?_,hf⟩
  exact fun x hx => ((hf x hx).comp (f := fun y => (t,y)) x
    (contDiffAt_const.prodMk contDiffAt_id)).of_le (by simp)

lemma local_branch (hf : Solves B.d h f) (hu : Realizes B f u)
    (hi : ∀ v, L (h^3) u v = 0 → v = 0) : LocalBranch B.d h f := by
  have hg : Smooth B.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  have h0 : B.d.perturb 0 = B.d := by simp [Data.perturb]
  have he := to_eqn hg (h := h) (f := f) (by rwa [h0]) hu
  obtain ⟨b,hb,W,hW,hstate⟩ := solve_parameter hf.1 he hi
  obtain ⟨V,hV⟩ := smooth_parameter hg (W := W)
    (hstate.mono fun t ht => ⟨ht.1,ht.2.1,ht.2.2.1⟩)
  rw [h0] at hV
  have hr : Realizes B (V h) u := by rw [← hW]; exact hV.self_of_nhds.1
  have hs := hr.eq hu
  have hc := close_two hb hf.2.1 (hV.mono fun t ht => ht.2.1.2.1) hs hV.self_of_nhds.2.2
  obtain ⟨a,ha,ht⟩ := Metric.mem_nhds_iff.mp ((hstate.and hV).and hc)
  refine ⟨a,ha,b,hb,V,hs,fun t ht' => ?_⟩
  obtain ⟨⟨H,ht1,ht2,ht3⟩,ht4⟩ := ht (show t ∈ ball h a by rwa [mem_ball,Real.dist_eq])
  refine ⟨ht2,ht4,ht3,fun v hv hc' => ?_⟩
  let y := res B (classical_cont hv.2.1)
  have hy : Realizes B v y := fun _ => rfl
  have h1 : u = res B (classical_cont hf.2.1) := ContinuousMap.ext fun x => (hu x).symm
  have hy' : dist y u < b := by rw [h1]; exact close_dist hb _ _ hc'
  have h2 := H.2.2.2 y hy' (to_eqn hg (h := t) (by rwa [h0]) hy)
  rw [h2] at hy
  exact hy.eq ht1


end Corner.Reduce

