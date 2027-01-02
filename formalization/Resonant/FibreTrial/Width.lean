module
public import Resonant.FibreAtlas.Square

@[expose] public noncomputable section
namespace Corner.FibreTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m j : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u V₀ w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k} {β : Weight B}
open FibreAction Away LogBounds OrbitJet
variable {ι : Type} {R : Regime ι} {V : Family N} {v : Normal}
  {D : Set (E N)} {δ : Data (k+1)} {Γ : Set (E (k+1))}
  {Y : Family (k+1+j)} {R₀ : Regime ℝ} {ℓ : ι → ℝ} {L K : ℝ}
  {G : Symmetries B} {F : ι → Field N} {W : ι → X B}
open Isolate Locality
open DirectTransfer (embed density_jets constant_rate)
open FibreVolume (norming)
open FibreBase Mixed
open Rotation (ray section_eq)
open FibreGauge (gain gain_smooth)
variable {d : Data N} {d' : Data m} {Φ : E m → E N}
  {T : ι → Field (k+1+j)} {Z₀ : ι → Field (k+1)}
  {A : Base (k+1)} {b₀ : Bool}
variable {Y₀ : Field (k+1+j)}
  {b₁ : Field (k+1)} {a₁ : E (k+1)} {x₁ : E (k+1+j)}
open FibreSpectrum (FamilyOf)
open LogMask (Localized)
open TubeChart FibrePull Coverage FibreSpectrum
variable {hp : HalfSpace A.d} {ha : Geometry (rotated A.d j r)} {β₀ : Weight A}
  {Γ₀ : Set (E (k+1))} {m₀ : ℕ} {P₀ : Feet (k+1) m₀} {𝓜 : Fin m₀ → Cylinder}
open PacketLift
variable {V₁ : Family (k+1)} {f₁ f₂ : Field (k+1)}
  {g₁ g₂ g₃ : ι → Field (k+1)} {u₁ u₂ : Packet m₀}
  {U₁ U₂ : ι → Packet m₀} {S : Meridian.Scale}
open PacketBounds
set_option linter.concreteInstances false
variable [warp : FibreGauge.Warp]

def Accurate (δ : Data (k+1)) (Γ : Set (E (k+1))) (j : ℕ) (ε : ℝ) :=
  ∀ x ∈ Locality.strip δ Γ (ε/2), FibreGauge.Warp.g (tau x) = gain j x

lemma width (H : AxialAssembly v δ Γ V₁ P₀ 𝓜 b₁)
    (hw : FibreGauge.Agrees j (tau '' Γ) warp) :
    ∃ ε, AxialRange v δ Γ V₁ P₀ 𝓜 b₁ ε ∧ Accurate δ Γ j ε := by
  let L := fun z : E (k+1) × ℝ => tau (δ.atR z.1 z.2)
  let T := {z | warp.g (L z) = FibreGauge.factor j (L z)}
  have h₀ : Γ ×ˢ ({0} : Set ℝ) ⊆ interior T := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    obtain rfl : t = 0 := ht
    rw [mem_interior_iff_mem_nhds]
    have hc : ContinuousAt L (x,0) := (Rotation.tau_smooth k).continuous.continuousAt.comp
      (RefBuild.atR_smooth H.geometry (H.label.1 hx) 0).continuousAt
    exact hc.eventually (hw _ ⟨x,hx,by simp [L,Data.atR]⟩)
  obtain ⟨U,V,_,hv,hu,hv',he⟩ := generalized_tube_lemma
    (label_compact H.geometry H.label) isCompact_singleton isOpen_interior h₀
  obtain ⟨a,ha,hb⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hv' (mem_singleton _)))
  obtain ⟨b,hb'⟩ := axial_choose_width H
  let e := min a b
  have ep : 0 < e := lt_min ha hb'.pos
  have le : e ≤ b := min_le_right _ _
  have lt := le.trans_lt hb'.lt
  refine ⟨e,⟨H,ep,lt,fun i => ?_⟩,?_⟩
  · have h := hb'.widths i
    exact ⟨h.toLayout,h.geom,ep,lt,fun t ht => h.bounds t (ht.trans le),
      fun p hp => h.weights p (hp.trans le)⟩
  · rintro _ ⟨x,hx,t,ht,rfl⟩
    have h : t ∈ V := hb (by
      rw [mem_ball,Real.dist_eq,sub_zero]
      exact ((abs_le.mpr ht).trans_lt (half_lt_self ep)).trans_le (min_le_left _ _))
    exact (show (x,t) ∈ T from interior_subset (he ⟨hu hx,h⟩))

end Corner.FibreTrial
