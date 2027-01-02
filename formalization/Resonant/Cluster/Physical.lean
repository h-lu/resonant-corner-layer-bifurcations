module
public import Resonant.Cluster.Integral
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
lemma synth_field {e : Fin k → Field N} (he : ∀ i, ClassicalField B.d (e i)) (ξ : E k) :
    ClassicalField B.d (synth e ξ) := by
  have hh : synth e ξ = ∑ i, ξ i • e i := by
    funext x
    simp [synth,Finset.sum_apply]
  rw [hh]
  exact sum_field (fun i => smul_field (he i) _)

lemma BlockEq.remove (H : BlockEq β h u T s w p ξ η) (hs : s ≠ 0)
    (ho : Ortho β T) : take β T s (w - put T s ξ) = 0 := by
  rw [map_sub,H.1,duality hs ho,sub_self]

lemma BlockEq.physical (H : BlockEq β h u T s w p ξ η) (hh : 0 < h)
    (hu : ClassicalField B.d (U h)) (hr : Realizes B (U h) u) (hf : ClassicalField B.d f)
    (hw : Realizes B f w) (hp : Realizes B g p) :
    Realizes B (fun y => Tphys B.d U β.field h f y + (β.field y)^2 * g y) (put T s η) := by
  have he := weight_real β (action_real hh hu hr hf hw H.2)
  have hx := he.add (weight_real β hp)
  rw [mul_sub,β.cancel,sub_add_cancel] at hx
  exact hx

lemma BlockEq.solves (H : BlockEq β h u T s w (p+w^2) ξ 0) (hh : 0 < h)
    (hu : ClassicalField B.d (U h)) (hr : Realizes B (U h) u) (hf : ClassicalField B.d f)
    (hw : Realizes B f w) (hp : Realizes B (residual B.d U h) p) :
    Solves B.d h (lift U h f) := by
  obtain ⟨A⟩ := resolution B hh hu
  have ha : A.base = u := ContinuousMap.ext hr
  rw [compatible (A := A) hp hf hw,ha]
  have hx := H.2
  rwa [map_zero,mul_zero,zero_sub] at hx

lemma GraphAt.lift_inertia (H : GraphAt β h u T s p W G ξ)
    (hs : Selected β U h u I T D a) (hc : 0 < c h)
    (hm : WCount B.d U β.field c h (Iio 0 \ I) m)
    (hu : ClassicalField B.d (U h)) (hr : Realizes B (U h) u)
    (hf : ClassicalField B.d f) (hw : Realizes B f (W ξ)) (hp : Realizes B (residual B.d U h) p)
    (hb : Narrow β a (W ξ)) (hz : G ξ = 0) :
    Solves B.d h (lift U h f) ∧ LiftInertia B.d h (lift U h f) (fderiv ℝ G ξ) m := by
  have he := H.near.self_of_nhds
  rw [hz] at he
  have hsol := he.solves H.pos hu hr hf hw hp
  exact ⟨hsol,hs.inertia hc hm hb H.tangent hsol (hr.add (hw.smul h))⟩


end Corner.Cluster
