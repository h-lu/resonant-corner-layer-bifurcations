module
public import Resonant.FibreShape.Band
public import Resonant.ShapeStrip.Regular
public import Resonant.ShapeStrip.Joint
public import Resonant.ShapeStrip.Matrix
public import Resonant.ShapeStrip.Patch

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeStrip.Regular
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
namespace AxialBlock
variable (B : AxialBlock v P)

lemma frame (hr : ρ ∈ P.I) : Frame (B.Y ρ) := Strip.frame (B.smooth hr)

lemma tube :
    ∀ᶠ t in 𝓝 (0:ℝ), ∀ ρ ∈ B.K, ∀ x,
      0 < (B.Y ρ).b (t * (B.Y ρ).a x) x ∧ 0 < (B.Y ρ).c (t * (B.Y ρ).a x) x := by
  let f (q : ℝ × Plane) := (q.2,q.1 * ShapeAngle.radius P q.2.1 q.2.2)
  let G (t : ℝ) (q : Plane) := 0 < (B.Y q.1).b (t * (B.Y q.1).a q.2) q.2 ∧
    0 < (B.Y q.1).c (t * (B.Y q.1).a q.2) q.2
  have he : ∀ᶠ t in 𝓝 (0:ℝ), ∀ q ∈ B.K ×ˢ Icc 0 period, G t q := by
    apply (B.compact.prod isCompact_Icc).eventually_forall_of_forall_eventually
    intro q hq
    have hp : q ∈ ShapeODE.Sector P.I := ⟨B.inside hq.1,trivial⟩
    have ha : ContinuousAt (Function.uncurry (ShapeAngle.radius P)) q :=
      ((ShapeAngle.radius_smooth B.family _ hp.1).2 q.2).continuousAt
    have hf : ContinuousAt f (0,q) := continuousAt_snd.prodMk (continuousAt_fst.mul
      (ha.comp (f := Prod.snd) (x := (0,q)) continuousAt_snd))
    have ht : f (0,q) = (q,0) := by simp [f]
    have hu := (ShapeMetric.radial_width B.family).smooth _ hp
    have hv := (ShapeMetric.radial_stretch B.family).smooth _ hp
    rw [← ht] at hu hv
    have hz := ShapeMetric.nonzero B.family hp
    have hb : 0 < Function.uncurry (ShapeMetric.width P) (f (0,q)) := ht.symm ▸ hz.1
    have hc : 0 < Function.uncurry (ShapeMetric.stretchX P) (f (0,q)) := ht.symm ▸ hz.2.1
    exact ((hu.continuousAt.comp hf).eventually (lt_mem_nhds hb)).and
      ((hv.continuousAt.comp hf).eventually (lt_mem_nhds hc))
  filter_upwards [he] with t ht ρ hr x
  have hg := B.frame (B.inside hr)
  have hp : Function.Periodic (fun x => G t (ρ,x)) period := by
    intro y
    simp only [G,hg.per y,hg.bp _ y,hg.cp _ y]
  obtain ⟨y,hy,hxy⟩ := hp.exists_mem_Ico₀ Meridian.positive x
  exact Eq.mpr hxy (ht (ρ,y) ⟨hr,Ico_subset_Icc_self hy⟩)

structure Regular (ρ h : ℝ) : Prop extends OpTime.Regular (B.Y ρ) h where
  shape : ρ ∈ P.I

lemma regular : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ B.K, B.Regular ρ h := by
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp B.tube
  filter_upwards [self_mem_nhdsWithin,Strip.log_pos,Strip.shrink.eventually (gt_mem_nhds hδ)]
    with h hh hl hsmall ρ hr
  have hp : 0 < h := hh
  have hbc (p : Plane) (k : InBand h p) : 0 < valB (B.Y ρ) h p ∧ 0 < valC (B.Y ρ) h p := by
    have hk : h*p.1 ∈ Metric.ball 0 δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos hp]
      exact (mul_le_mul_of_nonneg_left k hp.le).trans_lt hsmall
    have hbg := hb hk ρ hr p.2
    rwa [valB,valC,radius,mul_right_comm]
  have hj (p : Plane) : ContDiffAt ℝ ∞ (Function.uncurry (pot (B.Y ρ))) (h,p) :=
    (ShapeSum.axial_joint_raw B.choice.toChosen B.profiles B.family (B.inside hr) hp p.1 p.2).comp
      (f := fun q => (ρ,q)) (h,p) (contDiffAt_const.prodMk contDiffAt_id)
  exact ⟨⟨⟨B.frame (B.inside hr),hp,hl,fun p k => (hbc p k).1,fun p k => (hbc p k).2,
    fun z _ => ShapeSum.axial_periodic B.profiles B.family (B.inside hr) B.θ B.α h z,
    fun p _ => (hj p).comp (f := fun y => (h,y)) p (contDiffAt_const.prodMk contDiffAt_id)⟩,
    fun p _ => hj p⟩,B.inside hr⟩

def OpenAt (ρ h : ℝ) := ∀ᶠ q : Plane in 𝓝 (ρ,h), B.Regular q.1 q.2

lemma open_at : ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ ∈ interior B.K, B.OpenAt ρ h := by
  obtain ⟨δ,hδ,ht⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp B.regular
  filter_upwards [Ioo_mem_nhdsGT hδ] with h hh ρ hr
  filter_upwards [continuousAt_fst.eventually (mem_interior_iff_mem_nhds.mp hr),
    continuousAt_snd.eventually (isOpen_Ioo.eventually_mem hh)] with q hq hq'
  exact ht hq' _ hq
end AxialBlock
end Corner.ShapeStrip

-- Fibre-weighted version of Resonant.ShapeStrip.Joint
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : AxialBlock v P}
namespace AxialBlock.Regular
variable (D : B.Regular ρ h)
include D

lemma a_reg (p : Plane) : Joint (fun w p => (B.Y w.1).a p.2) ρ h p :=
  smooth_x (ShapeAngle.radius_smooth B.family) D.shape h p

lemma da (p : Plane) : Joint (fun w p => deriv (B.Y w.1).a p.2) ρ h p :=
  smooth_x (ShapeAngle.derivative B.family.1 (ShapeAngle.radius_smooth B.family)) D.shape h p

lemma r_reg (p : Plane) : Joint (fun w => radius (B.Y w.1) w.2) ρ h p :=
  (contDiffAt_fst.snd.mul (D.a_reg p)).mul contDiffAt_snd.fst

lemma b_reg (p : Plane) : Joint (fun w => valB (B.Y w.1) w.2) ρ h p := by
  have hn := smooth_x (ShapeAngle.pulled B.family B.family.2.2.2.2.1) D.shape h p
  exact (D.a_reg p).add ((D.r_reg p).mul ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) 0).contDiff.contDiffAt.comp _ hn))

lemma c_reg (hp : InBand h p) : Joint (fun w => valC (B.Y w.1) w.2) ρ h p := by
  have hg := smooth_x (ShapeAngle.derivative B.family.1
    (ShapeAngle.pulled B.family B.family.2.2.2.1)) D.shape h p
  have hn := smooth_x (ShapeAngle.derivative B.family.1
    (ShapeAngle.pulled B.family B.family.2.2.2.2.1)) D.shape h p
  have hz : deriv (B.Y ρ).γ p.2 + radius (B.Y ρ) h p • deriv (B.Y ρ).n p.2 ≠ 0 := by
    intro he
    have := D.cpos p hp
    simp only [valC,Cylinder.c,he,norm_zero,zero_div,lt_self_iff_false] at this
  exact ((hg.add ((D.r_reg p).smul hn)).norm ℝ hz).div
    (hg.norm ℝ (norm_pos_iff.mp (D.nz _))) (D.nz _).ne'

lemma log_reg (hp : InBand h p) : Joint (fun w => logVal (B.Y w.1) w.2) ρ h p := by
  have h₁ := D.pos p.2
  have h₂ := D.cpos p hp
  have h₃ := D.bpos p hp
  have h₄ : 0 < ρ := D.rho
  have hi : 0 < (B.Y ρ).a p.2 ^ 2 * valC (B.Y ρ) h p / (ρ * valB (B.Y ρ) h p ^ 1) := by
    positivity
  exact ((((D.a_reg p).pow 2).mul (D.c_reg hp)).div
    (contDiffAt_fst.fst.mul ((D.b_reg p).pow 1)) (mul_pos h₄ (pow_pos h₃ _)).ne').sqrt hi.ne'
    |>.log (D.valU_pos hp).ne'
end AxialBlock.Regular
end Corner.ShapeStrip

-- Fibre-weighted version of Resonant.ShapeStrip.Matrix
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : AxialBlock v P}
namespace AxialBlock.Regular
variable (D : B.Regular ρ h)
include D

lemma drift_reg (p : Plane) : Joint (fun w => drift (B.Y w.1)) ρ h p :=
  (contDiffAt_snd.fst.mul (D.da p)).div (D.a_reg p) (D.pos _).ne'

lemma dz_reg (hp : InBand h p) : Joint (fun w => rateZ (B.Y w.1) w.2) ρ h p :=
  slice (D.log_reg hp) _

lemma dx_reg (hp : InBand h p) : Joint (fun w => rateX (B.Y w.1) w.2) ρ h p :=
  (slice (D.log_reg hp) _).sub ((D.drift_reg p).mul (D.dz_reg hp))

lemma rowZ (hp : InBand h p) (i : Axis) : Joint (fun w p => dZ (B.Y w.1) w.2 p i) ρ h p := by
  fin_cases i
  · exact (D.dz_reg hp).neg
  · exact contDiffAt_const
  · exact contDiffAt_const

lemma rowX (hp : InBand h p) (i : Axis) : Joint (fun w p => dX (B.Y w.1) w.2 p i) ρ h p := by
  fin_cases i
  · exact (D.dx_reg hp).neg
  · exact (D.drift_reg p).neg
  · exact contDiffAt_const

lemma fz (p : Plane) : Joint (fun w => fZ (B.Y w.1) w.2) ρ h p :=
  ((D.b_reg p).div (D.a_reg p) (D.pos _).ne').pow 2

lemma fx (hp : InBand h p) : Joint (fun w => fX (B.Y w.1) w.2) ρ h p :=
  (((contDiffAt_fst.snd.mul contDiffAt_fst.fst).mul (D.b_reg p)).div
    ((D.a_reg p).mul (D.c_reg hp)) (mul_pos (D.pos _) (D.cpos _ hp)).ne').pow 2

lemma pot_reg (p : Plane) : Joint (fun w => pot (B.Y w.1) w.2) ρ h p :=
  (ShapeSum.axial_joint_raw B.choice.toChosen B.profiles B.family D.shape D.hp p.1 p.2).comp
    (f := fun q : Plane × Plane => (q.1.1,q.1.2,q.2)) ((ρ,h),p)
    (contDiffAt_fst.fst.prodMk (contDiffAt_fst.snd.prodMk contDiffAt_snd))

lemma fv (p : Plane) : Joint (fun w => fV (B.Y w.1) w.2) ρ h p :=
  ((D.b_reg p).pow 2).mul (D.pot_reg p)

lemma curved_reg (hp : InBand h p) (i j : Axis) :
    Joint (fun w p => Strip.curved (B.Y w.1) w.2 p i j) ρ h p :=
  ((((D.fz p).mul (D.rowZ hp i)).mul (D.rowZ hp j)).add
    (((D.fx hp).mul (D.rowX hp i)).mul (D.rowX hp j))).add
    (((D.fv p).mul contDiffAt_const).mul contDiffAt_const)
omit D in

lemma flat_reg (B : AxialBlock v P) (S : Scale) (ρ h : ℝ) (p : Plane) (i j : Axis) :
    Joint (fun w p => Strip.flat S (B.Y w.1) w.2 p i j) ρ h p :=
  (contDiffAt_const.add ((((contDiffAt_fst.snd.mul contDiffAt_fst.fst).pow 2).mul
    contDiffAt_const).mul contDiffAt_const)).add
    (((contDiffAt_const.mul (S.L.valid.smooth.comp contDiff_snd.fst).contDiffAt).mul
      contDiffAt_const).mul contDiffAt_const)
end AxialBlock.Regular
end Corner.ShapeStrip

-- Fibre-weighted version of Resonant.ShapeStrip.Patch
namespace Corner.ShapeStrip
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
variable {B : AxialBlock v P}
namespace AxialBlock.Regular
variable (D : B.Regular ρ h)
include D

lemma switched (p : Plane) : Joint (fun w p => switch (B.Y w.1) w.2 p.1) ρ h p :=
  (D.toRegular.switch_at p).comp (f := fun q : Plane × Plane => (q.1.2,q.2))
    ((ρ,h),p) (contDiffAt_fst.snd.prodMk contDiffAt_snd)

lemma corrected_at (S : Scale) (p : Plane) (i j : Axis) :
    Joint (fun w => Strip.correction S (B.Y w.1) w.2 i j) ρ h p := by
  by_cases hp : InBand h p
  · exact (D.switched p).mul ((D.curved_reg hp i j).sub (flat_reg B S ρ h p i j))
  have he := (OpTime.log_smooth D.hp).comp (f := fun q : Plane × Plane => q.1.2)
    ((ρ,h),p) contDiffAt_fst.snd
  have hf : ContinuousAt (fun q : Plane × Plane => 2 * Rlog q.1.2) ((ρ,h),p) :=
    continuousAt_const.mul he.continuousAt
  have ht : ∀ᶠ q : Plane × Plane in 𝓝 ((ρ,h),p), 2 * Rlog q.1.2 < |q.2.1| :=
    hf.eventually_lt continuousAt_snd.fst.abs (lt_of_not_ge hp)
  apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
  filter_upwards [ht,he.continuousAt.eventually (lt_mem_nhds D.log)] with q hq hh
  change 0 < Rlog q.1.2 at hh
  have hz : switch (B.Y q.1.1) q.1.2 q.2.1 = 0 := by
    by_contra hn
    have hu : |q.2.1 / Rlog q.1.2| < 2 :=
      abs_lt.mpr (D.cut.2.2.2 (subset_tsupport _
        (show _ ∈ Function.support (B.Y ρ).cutoff from hn)))
    rw [abs_div,abs_of_pos hh] at hu
    exact hq.not_ge ((div_lt_iff₀ hh).mp hu).le
  simp only [Function.uncurry,Strip.correction,mask,hz,zero_mul]
end AxialBlock.Regular
namespace AxialBlock.OpenAt
variable (H : B.OpenAt ρ h)
include H

lemma local_field (S : Scale) (i j : Axis) :
    OpTime.Local (fun q : Plane => Strip.correction S (B.Y q.1) q.2 i j) (2*(Rlog h+1)) (ρ,h) := by
  have hh : 0 < h := H.self_of_nhds.hp
  have ht := (OpTime.log_smooth hh).comp (f := Prod.snd) (ρ,h) contDiffAt_snd
  filter_upwards [H,ht.continuousAt.eventually (Iic_mem_nhds (lt_add_one _))]
    with q hq hb
  refine ⟨fun p => hq.corrected_at S p i j,(hq.corrected S i j).per,
    fun p hp => (hq.corrected S i j).off p (not_le_of_gt ?_)⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hb (by norm_num)) hp

lemma patch_smooth (S : Scale) :
    ContDiffAt ℝ ∞ (fun q : Plane => patch S (B.Y q.1) q.2) (ρ,h) :=
  ContDiffAt.sum fun i _ => ContDiffAt.sum fun j _ => (H.local_field S i j).entry S i j
end AxialBlock.OpenAt
end Corner.ShapeStrip
