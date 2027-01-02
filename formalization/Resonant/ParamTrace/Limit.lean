module
public import Resonant.FirstTrace.Frame

@[expose] public noncomputable section
namespace Corner.ParamTrace
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Up
variable {N n k : ℕ} {B : Base N} {x : E N}
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
  {F : Y → Field N} {G : Y → X B} {t : Y} {I : Opens Y}

omit [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] in
lemma tube_event {P : Y → E N → Prop} (B : Base N) (h : Y)
    (hp : ∀ x ∈ B.d.closed, ∀ᶠ z : Y × E N in 𝓝 (h,x), P z.1 z.2) :
    ∀ᶠ t in 𝓝 h, ∀ x ∈ B.d.closed, P t x := by
  let S := {z : Y × E N | P z.1 z.2}
  have hs : {h} ×ˢ B.d.closed ⊆ interior S := by
    rintro ⟨t,x⟩ ⟨ht,hx⟩
    obtain rfl : t = h := ht
    exact mem_interior_iff_mem_nhds.mpr (hp x hx)
  obtain ⟨A,D,ho,_,ht,hw,he⟩ := generalized_tube_lemma isCompact_singleton B.ok.compact
    isOpen_interior hs
  exact (ho.eventually_mem (ht (mem_singleton _))).mono fun t h' x hx =>
    interior_subset (he (show (t,x) ∈ A ×ˢ D from ⟨h',hw hx⟩))


def front (F : Y → Field N) (t : Y) (x : E N) := fderiv ℝ (fun a => F a x) t

omit [FiniteDimensional ℝ Y] in
lemma front_cont (hs : ContDiffAt ℝ 1 (Function.uncurry F) (t,x)) :
    ContinuousAt (Function.uncurry (front F)) (t,x) :=
  (NormalODE.left_reg (u := Function.uncurry F) (m := 0) hs (by simp)).continuousAt

lemma linear (hs : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 (Function.uncurry F) (t,x)) :
    ∃ T : Y →L[ℝ] X B, ∀ y, Realizes B (fun x => front F t x y) (T y) := by
  have hc (y : Y) : ContinuousOn (fun x => front F t x y) B.d.closed := by
    intro x hx
    exact (((front_cont (hs x hx)).comp (f := fun z => (t,z))
      (continuousAt_const.prodMk continuousAt_id)).clm_apply continuousAt_const).continuousWithinAt
  let L : Y →ₗ[ℝ] X B := {
    toFun := fun y => res B (hc y)
    map_add' := fun u v => ContinuousMap.ext fun x => map_add (front F t x) u v
    map_smul' := fun c u => ContinuousMap.ext fun x => map_smul (front F t x) c u }
  exact ⟨L.toContinuousLinearMap,fun _ _ => rfl⟩

lemma restrict (hs : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 (Function.uncurry F) (t,x))
    (hv : ∀ᶠ a in 𝓝 t, Realizes B (F a) (G a)) :
    DifferentiableAt ℝ G t ∧ ∀ y, Realizes B (fun x => front F t x y) (fderiv ℝ G t y) := by
  obtain ⟨T,ht⟩ := linear hs
  suffices h : HasFDerivAt G T t by
    exact ⟨h.differentiableAt,h.fderiv.symm ▸ ht⟩
  apply HasFDerivAt.of_isLittleO
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  have he : ∀ᶠ a in 𝓝 t, ∀ x ∈ B.d.closed, DifferentiableAt ℝ (fun y => F y x) a ∧
      ‖front F a x - front F t x‖ < c := by
    refine tube_event B t (P := fun a x => DifferentiableAt ℝ (fun y => F y x) a ∧
      ‖front F a x - front F t x‖ < c) ?_
    intro x hx
    have hh := front_cont (hs x hx)
    have hh' := (hh.sub (hh.comp (f := fun z : Y × E N => (t,z.2))
      (continuousAt_const.prodMk continuousAt_snd))).norm
    filter_upwards [(hs x hx).eventually (by simp),hh'.eventually
      (gt_mem_nhds (by simpa using hc))] with z hz hu
    exact ⟨(hz.comp (f := fun a => (a,z.2)) z.1
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt one_ne_zero,hu⟩
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff_ball.mp he
  filter_upwards [ball_mem_nhds t hδ,hv] with a ha hr
  refine (ContinuousMap.norm_le _ (mul_nonneg hc.le (norm_nonneg _))).mpr fun x => ?_
  simp only [ContinuousMap.sub_apply,← ht _ x,← hr x,← hv.self_of_nhds x]
  exact (convex_ball t δ).norm_image_sub_le_of_norm_fderiv_le' (𝕜 := ℝ)
    (f := fun y => F y x) (fun y hy => (hd y hy x x.2).1)
    (fun y hy => (hd y hy x x.2).2.le) (mem_ball_self hδ) ha



def Lift (B : Base N) (I : Opens Y) (F : Y → Field N) (G : Y → X B) :=
  ∀ t ∈ I, Realizes B (F t) (G t) ∧
    ∀ x ∈ B.d.closed, ContDiffAt ℝ ∞ (Function.uncurry F) (t,x)

lemma Lift.step (he : Lift B I F G) (ht : t ∈ I) :
    DifferentiableAt ℝ G t ∧ ∀ y, Realizes B (fun x => front F t x y) (fderiv ℝ G t y) :=
  restrict (fun x hx => ((he t ht).2 x hx).of_le (by simp))
    ((I.isOpen.eventually_mem ht).mono fun _ hi => (he _ hi).1)

lemma Lift.diff (he : Lift B I F G) (y : Y) :
    Lift B I (fun t x => front F t x y) (fun t => fderiv ℝ G t y) := by
  refine fun t ht => ⟨(he.step ht).2 _,fun x hx => ?_⟩
  exact (NormalODE.left_reg (u := Function.uncurry F) (m := ∞) ((he t ht).2 x hx)
    (by simp)).clm_apply contDiffAt_const

lemma Lift.smooth (he : Lift B I F G) : ContDiffOn ℝ ∞ G (I : Set Y) := by
  refine contDiffOn_infty.mpr fun n => ?_
  induction n generalizing F G with
  | zero =>
    rw [Nat.cast_zero,contDiffOn_zero]
    exact fun _ ht => (he.step ht).1.continuousAt.continuousWithinAt
  | succ n ih =>
    rw [Nat.cast_succ,contDiffOn_succ_iff_fderiv_of_isOpen I.isOpen]
    exact ⟨fun _ ht => (he.step ht).1.differentiableWithinAt,by simp,
      contDiffOn_clm_apply.mpr fun y => ih (he.diff y)⟩

lemma Lift.panel (he : Lift B I F G) (n : ℕ) : Panel I B n G := by
  induction n generalizing F G with
  | zero => exact he.smooth
  | succ n ih =>
    let L := fun j t => dir (F t) j
    let W := fun j t => Away.trace B (L j t)
    have hf (t) (ht : t ∈ I) : Smooth B.d.closed (F t) := fun x hx =>
      ((he t ht).2 x hx).comp (f := fun z => (t,z)) x (contDiffAt_const.prodMk contDiffAt_id)
    refine ⟨he.smooth,W,fun t ht => trace_grad (hf _ ht) (he _ ht).1,fun j => ih (F := L j) ?_⟩
    intro t ht
    refine ⟨trace_eq B (dir_smooth (hf t ht) j),fun x hx => ?_⟩
    have h : ContDiffAt ℝ ∞ (Function.uncurry (fun p : Y × E N => F p.1)) ((t,x),x) :=
      ((he t ht).2 x hx).comp (f := fun p : (Y × E N) × E N => (p.1.1,p.2)) ((t,x),x)
        (contDiffAt_fst.fst.prodMk contDiffAt_snd)
    exact (h.fderiv (g := Prod.snd) (m := ∞) contDiffAt_snd (by simp)).clm_apply contDiffAt_const


end Corner.ParamTrace
