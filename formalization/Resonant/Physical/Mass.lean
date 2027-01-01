module
public import Resonant.Physical.Density

/-! The physical mass inner product is represented by the genuine
multiplication operator √(c h)/b on L²(Ω). -/
@[expose] public noncomputable section
namespace Corner.Physical
open MeasureTheory Set Filter Topology Metric
open scoped ContDiff RealInnerProductSpace ENNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {f g b : Field N} {U : Family N} {h : ℝ} {c : Line}

structure Setup (d : Data N) (U : Family N) (h : ℝ) (b : Field N) (c : Line) : Prop where
  geom : Geometry d
  pos : 0 < h
  reg : ∀ x ∈ d.closed, ContDiffAt ℝ 2 (U h) x
  sm : Smooth d.closed b
  bp : ∀ x ∈ d.closed, 0 < b x
  cp : 0 < c h

lemma boundedLp (hd : Geometry d) (hf : ContinuousOn f d.closed) :
    MemLp f ∞ (volume.restrict d.Ω) := by
  have := hd.finite
  obtain ⟨C,hC⟩ := hd.compact.exists_bound_of_continuousOn hf
  apply MemLp.of_bound ((hf.mono subset_closure).aestronglyMeasurable hd.isOpen.measurableSet) C
  filter_upwards [ae_restrict_mem hd.isOpen.measurableSet] with x hx
  exact hC x (subset_closure hx)

def mult (hd : Geometry d) (hf : ContinuousOn f d.closed) : H d →L[ℝ] H d :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (volume.restrict d.Ω) ∞ 2 2 ((boundedLp hd hf).toLp f)

lemma mult_ae (hd : Geometry d) (hf : ContinuousOn f d.closed)
    {v : H d} (hv : ⇑v =ᵐ[volume.restrict d.Ω] g) :
    ⇑(mult hd hf v) =ᵐ[volume.restrict d.Ω] fun x => f x * g x := by
  rw [mult,ContinuousLinearMap.holderL_apply_apply]
  refine EventuallyEq.trans ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder _ _) ?_
  filter_upwards [(boundedLp hd hf).coeFn_toLp,hv] with x hx hx'
  simp [hx,hx']

namespace Setup
variable (s : Setup d U h b c)
include s

lemma plain : Setup d U h 1 1 :=
  ⟨s.geom,s.pos,s.reg,fun _ _ => contDiffAt_const,fun _ _ => one_pos,one_pos⟩

lemma b_cont : ContinuousOn b d.closed :=
  fun x hx => (s.sm x hx).continuousAt.continuousWithinAt

lemma z_cont : ContinuousOn (Z d U h) d.closed :=
  (continuousOn_const.mul ((show ContinuousOn (U h) d.closed from
    fun x hx => (s.reg x hx).continuousAt.continuousWithinAt).sub
    (fun x hx => (s.geom.mean_smooth x hx).continuousAt.continuousWithinAt))).div_const h

lemma weight_cont : ContinuousOn (fun x => Real.sqrt (c h) / b x) d.closed :=
  continuousOn_const.div s.b_cont (fun x hx => (s.bp x hx).ne')

lemma inv_cont : ContinuousOn (fun x => b x / Real.sqrt (c h)) d.closed :=
  s.b_cont.div_const _

def M : H d →L[ℝ] H d := mult s.geom s.weight_cont
def K : Space s.geom →L[ℝ] H d := s.M.comp (J s.geom)

lemma M_ae {v : H d} (hv : ⇑v =ᵐ[volume.restrict d.Ω] f) :
    ⇑(s.M v) =ᵐ[volume.restrict d.Ω] fun x => Real.sqrt (c h) / b x * f x :=
  mult_ae s.geom s.weight_cont hv

lemma M_bij : Function.Bijective s.M := by
  let T := mult s.geom s.inv_cont
  have hp := (Real.sqrt_pos.mpr s.cp).ne'
  have hi : Function.LeftInverse T s.M := by
    intro v
    apply Lp.ext
    refine (mult_ae s.geom s.inv_cont (s.M_ae (v := v) EventuallyEq.rfl)).trans ?_
    filter_upwards [ae_restrict_mem s.geom.isOpen.measurableSet] with x hx
    have := (s.bp x (subset_closure hx)).ne'
    field_simp
  have hj : Function.RightInverse T s.M := by
    intro v
    apply Lp.ext
    refine (s.M_ae (mult_ae s.geom s.inv_cont (v := v) EventuallyEq.rfl)).trans ?_
    filter_upwards [ae_restrict_mem s.geom.isOpen.measurableSet] with x hx
    have := (s.bp x (subset_closure hx)).ne'
    field_simp
  exact ⟨hi.injective,hj.surjective⟩

lemma K_inj : Function.Injective s.K := s.M_bij.1.comp (J_inj s.geom)
lemma K_dense : DenseRange s.K :=
  s.M_bij.2.denseRange.comp (dense_J s.geom) s.M.continuous
lemma K_compact : IsCompactOperator s.K := (compact_J s.geom).clm_comp s.M

lemma mass {v w : H d} (hv : ⇑v =ᵐ[volume.restrict d.Ω] f)
    (hw : ⇑w =ᵐ[volume.restrict d.Ω] g) : ⟪s.M v,s.M w⟫ = weighted d b c h f g := by
  rw [inner_ae (s.M_ae hv) (s.M_ae hw),weighted,Pairing]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have h' := congrArg (fun y => y / (b x)^2 * f x * g x) (Real.sq_sqrt s.cp.le)
  exact Eq.trans (by dsimp; ring) h'

lemma K_mass {v w : Space s.geom} {F G : PhysicalJet N} (hv : Represents v F)
    (hw : Represents w G) : ⟪s.K v,s.K w⟫ = weighted d b c h F.val G.val := by
  change ⟪s.M (J _ v),s.M (J _ w)⟫ = _
  rw [J_val,J_val]
  exact s.mass hv.1 hw.1

end Setup
end Corner.Physical
