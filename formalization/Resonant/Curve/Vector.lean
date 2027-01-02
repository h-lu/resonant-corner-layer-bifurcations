module
public import Resonant.Curve.Turn

@[expose] public noncomputable section
namespace Corner.Curve
open Set Filter Topology Metric MeasureTheory TopologicalSpace Physical Outside
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 500000
variable {d : Data 2} {D : Set (E 2)} {T : Collar d}
  {x y w e : E 2} {f : Field 2} {g u : ℝ → E 2} {F : E 2 → E 2}
  {a b c r s t h ρ z : ℝ} {v : Normal}


def motion (T : Collar d) (f : Field 2) (x : E 2) := f x • tangent d (T.π x)

structure Along (T : Collar d) (F : E 2 → E 2) : Prop where
  ready : Stream.Ready F
  agrees : ∀ x ∈ d.surface, F x = tangent d x
  orth : ∀ x ∈ RefBuild.region T, fderiv ℝ T.ρ x (F x) = 0

lemma strip_region (hd : Geometry d) (T : Collar d) (hb : b < d.r₀) :
    Locality.strip d d.surface b ⊆ RefBuild.region T := by
  rintro _ ⟨y,hy,t,ht,rfl⟩
  apply (infDist_le_dist_of_mem hy).trans_lt
  rw [tube_distance hd hy]
  exact (abs_le.mpr ht).trans_lt (hb.trans T.radius)

lemma field (hd : Geometry d) (T : Collar d) : ∃ F, Along T F := by
  have hs : Label d d.surface := ⟨Subset.rfl,fun _ _ => connectedComponentIn_subset _ _⟩
  obtain ⟨b,hb,hb'⟩ := exists_between hd.tube.1
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  obtain ⟨f,hf⟩ := Locality.cut hd hs ha ha' hb'
  refine ⟨motion T f,⟨?_,?_⟩,?_,?_⟩
  · apply contDiff_iff_contDiffAt.mpr
    intro x
    by_cases hx : x ∈ Locality.strip d d.surface b
    · have hr := strip_region hd T hb' hx
      exact hf.reg.contDiffAt.smul ((tangent_smooth hd (RefBuild.foot_mem hr)).comp x
        (T.local_info _ hr).2.2.1)
    · refine (contDiffAt_const (c := (0:E 2))).congr_of_eventuallyEq ?_
      filter_upwards [hf.off hx] with y hy
      simp [motion,show f y = 0 from hy]
  · have hc : HasCompactSupport f :=
      (Locality.strip_compact hd hs b).of_isClosed_subset (isClosed_tsupport _) hf.supp
    apply IsCompact.of_isClosed_subset hc (isClosed_tsupport _)
    apply closure_mono
    intro x hx
    exact fun h => hx (by rw [motion,show f x = 0 from h,zero_smul])
  · intro x hx
    have hx' : x ∈ Locality.strip d d.surface a :=
      ⟨x,hx,0,⟨neg_nonpos.mpr ha.le,ha.le⟩,by simp [Data.atR]⟩
    rw [motion,hf.on _ hx',one_smul,(T.base hd hx).2]
  · intro x hx
    rw [← inner_gradient_left,RefBuild.normal_distance hd hx,motion,real_inner_smul_right,
      perp,mul_zero]


end Corner.Curve
