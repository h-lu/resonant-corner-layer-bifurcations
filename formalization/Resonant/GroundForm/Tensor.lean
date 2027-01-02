module
public import Resonant.GroundBand.Momentum
public import Resonant.Carrier.Equation

@[expose] public noncomputable section
namespace Corner.GroundForm
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip Rayleigh Rungs
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ γ η d A D B : ℝ} {S : Scale} {i j : Axis} {l k m n N : ℕ}
  {q p : Meridian.Index} {σ : Bool} {u w y f g : graph S.A} {T U : Op S}
  {W : Submodule ℂ (graph S.A)} {P : Problem S}
open GroundBand 
variable {F G : Strip.Field} {d₁ d₂ : ℝ → ℂ} {U V : Line} {p₀ : Plane} {y₁ y₂ : Meridian.H}

def radial (S : Scale) (i : Axis) := if i = 1 then deriv (S.L.φ 0) else S.L.φ 0
def circle (d : ℝ → ℂ) (i : Axis) := if i = 2 then deriv d else d

lemma separated (hf : f ∈ GroundBand.first S) :
    ∃ d, Carrier.Circular d ∧ Rep (J S.A f) (tensor (S.L.φ 0) d) := by
  induction hf using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨k,rfl⟩ := hu
    exact ⟨harm k,⟨harm_smooth _,harm_periodic _⟩,(lifted S (test S.L (0,k))).val⟩
  | zero =>
    refine ⟨0,⟨contDiff_const,fun _ => rfl⟩,?_⟩
    rw [map_zero,show tensor (S.L.φ 0) 0 = 0 by ext; simp [tensor,Meridian.angular]]
    exact Rep.zero
  | add _ _ _ _ h₁ h₂ =>
    obtain ⟨d,hd,hr⟩ := h₁
    obtain ⟨e,he,hs⟩ := h₂
    refine ⟨d+e,hd.add he,?_⟩
    rw [map_add,show tensor (S.L.φ 0) (d+e) = tensor (S.L.φ 0) d + tensor (S.L.φ 0) e by
      funext z x; simp only [tensor,Pi.mul_apply,Meridian.angular,Pi.add_apply,mul_add]]
    exact hr.add hs
  | smul a _ _ he =>
    obtain ⟨d,hd,hr⟩ := he
    refine ⟨a • d,hd.scale a,?_⟩
    rw [map_smul,show tensor (S.L.φ 0) (a • d) = a • tensor (S.L.φ 0) d by
      funext z x; simp only [tensor,Pi.mul_apply,Meridian.angular,Pi.smul_apply,smul_eq_mul]; ring]
    exact hr.smul a

lemma radial_ok (S : Scale) (i : Axis) : Carrier.Radial (radial S i) := by
  have he : Carrier.Radial (S.L.φ 0) :=
    ⟨S.L.smooth 0,axial_rapid (S.L.smooth 0) (S.L.tail 0)⟩
  unfold radial
  split
  · exact he.first
  exact he

lemma tensor_slot (hd : Carrier.Circular d₁) (hr : Rep (J S.A f) (tensor (S.L.φ 0) d₁))
    (i : Axis) : Rep (slot S i f) (tensor (radial S i) (circle d₁ i)) := by
  have he := tensor_rapid (S.L.smooth 0) (S.L.tail 0) hd.smooth hd.per
  have hj : f = Meridian.lift S he := J_injective S.L S.A (hr.eq (lifted S he).val)
  rw [hj]
  have ht := lifted S he
  fin_cases i
  · exact ht.val
  · have hz := ht.z
    change Rep _ (dz _) at hz
    rw [tensor_z ((S.L.smooth 0).differentiable (by simp))] at hz
    exact hz
  · have hx := ht.x
    change Rep _ (dx _) at hx
    rw [Carrier.tensor_x _ hd] at hx
    exact hx

end Corner.GroundForm
