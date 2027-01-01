module
public import Resonant.Folds.Weak

/-! The Neumann solution operator on the real Banach algebra of
continuous functions. Both directions of its classical realization
will be used in the fold equations. -/
@[expose] public noncomputable section
namespace Corner.Folds
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical Nonlinear
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 850000
variable {N : ℕ}
variable {B : Base N} {x y : E N} {f g : Field N} {u v w : X B} {h a : ℝ}

def smoothRep (u : X B) : Field N := (first u).choose
lemma rep_smooth (u : X B) : ContDiff ℝ 1 (smoothRep u) := (first u).choose_spec.1
lemma rep_ae (u : X B) : ⇑(J B.ok (soh B u)) =ᵐ[volume.restrict B.d.Ω] smoothRep u :=
  (first u).choose_spec.2

def output (u : X B) : X B := res B (rep_smooth u).continuous.continuousOn

lemma output_eq (u : X B) : emb B (output u) = J B.ok (soh B u) :=
  Lp.ext ((into_res B _).trans (rep_ae u).symm)

lemma output_bound (u : X B) : ‖output u‖ ≤ ‖u‖ := by
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  intro x
  apply le_closed B.ok (f := fun y => ‖smoothRep u y‖) (g := fun _ => ‖u‖)
    (rep_smooth u).continuous.norm.continuousOn continuousOn_const _ x x.2
  filter_upwards [rep_ae u,weak_bound u] with x hx hn
  rw [← hx]
  exact hn

def S (B : Base N) : X B →L[ℝ] X B :=
  LinearMap.mkContinuous
    { toFun := output
      map_add' := by
        intro u v
        apply emb_inj B
        rw [map_add,output_eq,output_eq,output_eq,map_add,map_add]
      map_smul' := by
        intro a u
        change output (a • u) = a • output u
        apply emb_inj B
        rw [map_smul,output_eq,output_eq,map_smul,map_smul] }
    1 (fun u => by rw [one_mul]; exact output_bound u)

lemma S_eq (u : X B) : emb B (S B u) = J B.ok (soh B u) := output_eq u
lemma S_rep (u : X B) (x : B.d.closed) : S B u x = smoothRep u x := rfl
lemma S_bound (u : X B) : ‖S B u‖ ≤ ‖u‖ := output_bound u

lemma S_symmetric (u v : X B) : pair B (S B u) v = pair B u (S B v) := by
  rw [pair_inner,pair_inner,S_eq,S_eq,real_inner_comm (emb B v),
    ← variational v (soh B u),← variational u (soh B v),real_inner_comm (G B.ok (soh B u)),
    real_inner_comm (J B.ok (soh B u))]

lemma S_original (B : Base N) (hf : ClassicalField B.d f) (u : X B)
    (he : ∀ x : B.d.closed, f x - Lap f x = u x) :
    S B u = res B (classical_cont hf) := by
  have hu : emb B u = (unitOp B).load hf := by
    apply Lp.ext
    filter_upwards [emb_eq u,(unitOp B).load_eq hf,
      ae_restrict_mem B.ok.isOpen.measurableSet] with x hx hl h
    rw [hx,hl,extn_eq u (subset_closure h),← he]
    simp [Outside.Operator.source,unitOp]
  apply emb_inj B
  rw [S_eq,soh,ContinuousLinearMap.comp_apply,hu]
  exact Lp.ext (((unitOp B).realize hf).trans (into_res B _).symm)

lemma S_classical (B : Base N) (hf : ∀ x ∈ B.d.closed, ContDiffAt ℝ 1 f x)
    (u : X B) (he : ∀ x : B.d.closed, f x = u x) :
    ∃ g, ClassicalField B.d g ∧ (∀ x : B.d.closed, g x = S B u x) ∧
      ∀ x : B.d.closed, g x - Lap g x = u x := by
  let F := fun p : E N × ℝ => p.2 - f p.1
  have hs : Source B.d F := fun x hx t =>
    contDiffAt_snd.sub ((hf x hx).comp (x,t) contDiffAt_fst)
  have hw : WeakLap (soh B u) (fun x => F (x,J B.ok (soh B u) x)) := by
    intro w
    refine Eq.trans (congrArg (⟪G B.ok (soh B u),G B.ok w⟫ + ·) (integral_congr_ae ?_)) (weak u w)
    filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
    simp only [F,extn_eq _ (subset_closure hx)]
    rw [show f x = u ⟨x,subset_closure hx⟩ from he ⟨x,subset_closure hx⟩]
  obtain ⟨g,hg,hr,heq⟩ := regular hs (weak_bound u) hw
  refine ⟨g,hg,?_,?_⟩
  · have h := eq_closed B.ok (classical_cont hg) (rep_smooth u).continuous.continuousOn
      ((val hr).symm.trans (rep_ae u))
    exact fun x => h x.2
  · have h : Same B.d (g - Lap g) f := by
      refine eq_closed B.ok ((classical_cont hg).sub (lap_cont hg.1))
        (fun _ hx => (hf _ hx).continuousAt.continuousWithinAt) ?_
      filter_upwards [ae_restrict_mem B.ok.isOpen.measurableSet] with x hx
      simp [heq x hx,F]
    exact fun x => (h x.2).trans (he x)

end Corner.Folds
