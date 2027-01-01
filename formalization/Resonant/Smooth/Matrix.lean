module
public import Resonant.Smooth.Gain

@[expose] public noncomputable section
namespace Corner.Up
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}


variable {Y : Fin N → E N → E N}

/-- Complete the tangential directions to a full invertible map at x.
We only use the inverse as a germ at x. -/
def frame (e : E N) (Y : Fin N → E N → E N) (y : E N) : E N →L[ℝ] E N :=
  (∑ i, (EuclideanSpace.proj i : E N →L[ℝ] ℝ).smulRight (Y i y)) +
    (height e).smulRight e

lemma frame_apply (e : E N) (Y : Fin N → E N → E N) (y v : E N) :
    frame e Y y v = (∑ i, v i • Y i y) + height e v • e := by
  simp [frame]

lemma frame_at (hY : ∀ i, Y i x = proj e (standard i)) :
    frame e Y x = ContinuousLinearMap.id ℝ (E N) := by
  apply ContinuousLinearMap.ext
  intro w
  have hh := congrArg (proj e) (vector_sum w)
  simp only [map_sum,map_smul] at hh
  rw [frame_apply]
  simp only [hY,hh,proj_add,ContinuousLinearMap.id_apply]

lemma resolve_directions (hs : ∀ i, ContDiff ℝ (n+3:ℕ) (Y i))
    (he : ‖e‖ = 1) (hY : ∀ i, Y i x = proj e (standard i)) :
    ∃ (c : E N → Fin N → Field N) (b : E N → Field N),
      (∀ v i, ContDiffAt ℝ (n+3:ℕ) (c v i) x) ∧
      (∀ v, ContDiffAt ℝ (n+3:ℕ) (b v) x) ∧
      (∑ i : Fin N, (b (standard i) x)^2) ≠ 0 ∧
      ∀ᶠ y in 𝓝 x, ∀ v : E N, v = (∑ i, c v i y • Y i y) + b v y • e := by
  have h : ContDiffAt ℝ (n+3:ℕ) (frame e Y) x := by
    refine ContDiffAt.add ?_ contDiffAt_const
    apply ContDiffAt.sum
    intro i _
    exact ((ContinuousLinearMap.smulRightL ℝ (E N) (E N))
      (EuclideanSpace.proj i)).contDiff.contDiffAt.comp x (hs i).contDiffAt
  have hi : (frame e Y x).IsInvertible := by
    rw [frame_at hY]
    exact ⟨ContinuousLinearEquiv.refl ℝ (E N),rfl⟩
  let M := fun y => (frame e Y y).inverse
  have hm : ContDiffAt ℝ (n+3:ℕ) M x := hi.contDiffAt_map_inverse.comp x h
  let c := fun v i y => M y v i
  let b := fun v y => height e (M y v)
  refine ⟨c,b,fun v i => (EuclideanSpace.proj i : E N →L[ℝ] ℝ).contDiff.contDiffAt.comp x
    (hm.clm_apply contDiffAt_const), fun v => (height e).contDiff.contDiffAt.comp x
      (hm.clm_apply contDiffAt_const),?_,?_⟩
  · exact (factor_pos he (L := M x) (by
      simp only [M,frame_at hY,ContinuousLinearMap.inverse_id]
      exact fun v => ⟨v,rfl⟩)).ne'
  filter_upwards [h.continuousAt.eventually hi.eventually_nhds] with y hy v
  change v = (∑ i, (M y v) i • Y i y) + height e (M y v) • e
  rw [← frame_apply]
  change v = frame e Y y ((frame e Y y).inverse v)
  obtain ⟨L,hL⟩ := hy
  rw [← hL,ContinuousLinearMap.inverse_equiv]
  exact (L.apply_symm_apply v).symm

end Corner.Up

