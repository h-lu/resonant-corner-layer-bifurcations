module
public import Resonant.NormalODE.Physical
public import Resonant.Zoom.Norm
public import Resonant.Outside.Chart

/-! Lemma 2.2. Apply the normal inverse to the actual nearest-point map. -/
public section
namespace Corner
open Set Filter Topology Metric NormalODE
open scoped ContDiff RealInnerProductSpace
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {D : Set (E N)}

lemma NormalODE.collar_facts (hd : Geometry d) (hD : Label d D)
    (T : Outside.Collar d) : TubeFacts d D T.π := by
  intro y hy
  have hb := (T.base hd hy).2
  have ht := (T.local_info y (T.near hd hy).self_of_nhds).2.2.1.continuousAt
  have hc := Zoom.same_component hd hy
  rw [← hb] at hc
  refine ⟨hb,?_⟩
  filter_upwards [T.near hd hy,Zoom.around_normal hd hy,ht.eventually hc] with x hx hn h
  have hh := T.local_info x hx
  have hs := hh.2.2.2.1
  refine ⟨hn,hh.2.2.1,hs,fun e => ?_,?_⟩
  · rw [project,Data.normal,real_inner_smul_left,inner_gradient_left,T.tangent hd hx,
      mul_zero,zero_smul,sub_zero]
  have hm := h hs
  rw [hb] at hm
  exact Zoom.label_iff hD hy hm

theorem normalInversion (v : Normal) (hv : Calibrated v) (d : Data N) (hd : Geometry d)
    (D : Set (E N)) (hD : Label d D) :
    NormalInverse v d D ∧ ShiftedInverse v d D ∧ SmoothNormalParameters v d D := by
  obtain ⟨T⟩ := Outside.collar hd
  refine physical_inverse ⟨hd.surface_compact,?_,Zoom.norm_times d,?_,hD.1⟩
    hv (collar_facts hd hD T) (fun h => Zoom.root_laws h)
  · intro y hy
    have hp := hd.positive _ hy
    have hg := Physical.smooth_grad (k := ∞) ((hd.gap_smooth _ hy.1).of_le (by simp))
    exact ⟨hg.norm ℝ (norm_pos_iff.mp hp),hp⟩
  exact fun _ hy => Zoom.W_value hd hD hy

end Corner
