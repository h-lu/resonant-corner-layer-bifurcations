module
public import Resonant.AngularCut.Multiplier

@[expose] public noncomputable section
namespace Corner.AngularCut
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d₀ A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand
open SmallBand
open Carrier (Circular)
variable {U V : Wave} {F G : Line} {d d₁ d₂ : ℝ → ℂ} {e e₁ e₂ : Meridian.H}
open GroundSlice
open SmallEnergy
variable {u' w' w'' f' : graph S.A} {R : Strip.Field}

structure Mask (F : Line) (u u' : graph S.A) : Prop where
  val : J S.A u' = act F (J S.A u)
  z : Meridian.Z S.A u' = act F (Meridian.Z S.A u)
  x : X S.A u' = act F (X S.A u) + act (deriv F) (J S.A u)
  normal : Meridian.B S.A u' = act F (Meridian.B S.A u)

lemma Mask.add (hu : Mask F u u') (hw : Mask F w w') : Mask F (u+w) (u'+w') := by
  constructor <;> simp only [map_add,hu.val,hu.z,hu.x,hu.normal,hw.val,hw.z,hw.x,hw.normal]
  abel

lemma Mask.slot_eq (hu : Mask F u u') (i : Axis) :
    slot S i u' = act F (slot S i u) + (if i = 2 then act (deriv F) (J S.A u) else 0) := by
  fin_cases i
  · exact hu.val.trans (add_zero _).symm
  · exact hu.z.trans (add_zero _).symm
  exact hu.x

lemma exists_mask (H : Window F) (hr : Rep (J S.A u) U) (hu : rapidWave U) :
    ∃ u', Mask F u u' := by
  have he : u = Meridian.lift S hu := J_injective S.L S.A (hr.eq (lifted S hu).val)
  subst u
  have h := lifted S hu
  have h' := lifted S (H.rapid_point hu)
  have hz : dz (point F U) = point F (dz U) := by
    funext z x
    exact ((has_dz hu z x).const_mul (F x:ℂ)).deriv
  have hx : dx (point F U) = point F (dx U) + point (deriv F) U := by
    funext z x
    exact (((((H.smooth.differentiable (by simp)) x).hasDerivAt.ofReal_comp).mul
      (has_dx hu z x)).deriv.trans (add_comm ..))
  refine ⟨_,h'.val.eq (H.rep h.val),?_,?_,?_⟩
  · have ht : Rep _ (dz _) := h'.z
    rw [hz] at ht
    exact ht.eq (H.rep h.z)
  · have ht : Rep _ (dx _) := h'.x
    rw [hx] at ht
    exact ht.eq ((H.rep h.x).add (H.first.rep h.val))
  · have ht := H.rep h.weight
    rw [show point F (times S.A (waveJet U).val) = times S.A (point F U) by
      funext z x
      simp only [point,waveJet,times,mul_left_comm]] at ht
    exact h'.weight.eq ht

lemma orthogonal (hw : Rest w) (hf : Bottom f) : ⟪J S.A f,J S.A w⟫_ℂ = 0 := by
  refine hf.extend (P := fun f => ⟪J S.A f,J S.A w⟫_ℂ = 0)
    (isClosed_eq ((J S.A).continuous.inner continuous_const) continuous_const) ?_
  intro f hf
  induction hf using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i,rfl⟩ := hy
    exact hw i
  | zero => simp
  | add _ _ _ _ h₁ h₂ => rw [map_add,inner_add_left,h₁,h₂,add_zero]
  | smul c _ _ ht => rw [map_smul,inner_smul_left,ht,mul_zero]

lemma Mask.rest (ha : Mask F w w') (H : Window F) (hw : Rest w) : Rest w' := by
  intro i
  have hd : Circular (harm i) := ⟨harm_smooth _,harm_periodic _⟩
  have ht := represents S (H.circ.mul hd)
  have he := ht.eq (H.pure (vector_rep S.L (0,i)))
  rw [ha.val,← H.move,← he]
  exact orthogonal hw (bottom ht)

end Corner.AngularCut
