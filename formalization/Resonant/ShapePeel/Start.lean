module
public import Resonant.ShapePeel.Potential
public import Resonant.ShapePeel.Taylor

@[expose] public noncomputable section
namespace Corner.ShapePeel
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {a b h t x z r s c C ρ ε δ : ℝ} {S : Scale} {i j : Axis} {l k m n : ℕ} {p q : Plane}
open ShapeStrip ShapeOrder ShapeTaylor
open ShapeODE (Profile Sector Growing)
variable {B : Block v P} {u : graph S.A} {σ τ : Bool} {γ D : ℝ}
variable {U V W : Profile} {f g : Line} {κ : Bool} {m₀ : ℤ}
open ShapeSlide
open ShapePotential (read)
variable {R T : ShapeOrder.Family} {A E : ℕ → Profile}

def prepend (U : Profile) (A : ℕ → Profile) : ℕ → Profile
  | 0 => U
  | i+1 => A i

lemma Source.prepend (hr : Source I R A) (hu : Symbolic I U) :
    Source I (read U + step * R) (ShapePeel.prepend U A) := by
  constructor
  · rintro (_|i)
    · exact hu
    exact hr.reg i
  intro K d n
  cases n with
  | zero =>
    rw [sample_zero,sub_zero]
    exact (hu.size d).add (((step_size K).mul (hr.size d)).lower (by decide))
  | succ n =>
    have ht := (step_size K).mul (hr.rem d n)
    rw [add_comm 1] at ht
    rw [sample_tail,ShapePeel.prepend,add_sub_add_left_eq_sub,← mul_sub]
    exact ht

lemma empty (I : Set ℝ) : Source I 0 0 := by
  refine ⟨fun _ => Symbolic.zero I,fun K _ n => ?_⟩
  have he : sample 0 n = 0 := by ext; simp [sample]
  rw [he,sub_zero]
  exact Size.zero _ _

def Start (I : Set ℝ) (R : ShapeOrder.Family) (U V : Profile) :=
  ∃ A, Source I R A ∧ EqOn (A 0) U (Sector I) ∧ EqOn (A 1) V (Sector I)

namespace Start
variable {U' V' : Profile}

lemma fixed (hu : Symbolic I U) : Start I (read U) U 0 := by
  have h := (empty I).prepend hu
  rw [mul_zero,add_zero] at h
  exact ⟨_,h,fun _ _ => rfl,fun _ _ => rfl⟩

lemma constant (I : Set ℝ) (c : ℝ) : Start I (ShapeOrder.const c) (fun _ _ => c) 0 :=
  fixed (U := fun _ _ => c) ⟨_,Growing.constant _ _⟩

lemma congr (hr : Start I R U V) (hu : EqOn U U' (Sector I)) (hv : EqOn V V' (Sector I)) :
    Start I R U' V' := by
  obtain ⟨A,h,h₀,h₁⟩ := hr
  exact ⟨_,h,h₀.trans hu,h₁.trans hv⟩

lemma moving (hu : Radial K U) (ho : IsOpen K) (hi : I ⊆ K) :
    Start I (slide U) (fun p _ => U p 0) (fun p z => z * deriv (U p) 0) :=
  ⟨_,(slide_source ho hu).restrict ho hi,
    fun _ _ => funext (jet_zero _ _),fun _ _ => funext (jet_one _ _)⟩

lemma shift (hr : Start I R U V) : Start I (step * R) 0 U := by
  obtain ⟨A,h,h₀,_⟩ := hr
  have ht := h.prepend (Symbolic.zero I)
  rw [show read 0 = 0 from rfl,zero_add] at ht
  exact ⟨_,ht,fun _ _ => rfl,h₀⟩

lemma add (hr : Start I R U V) (ht : Start I T U' V') (ho : IsOpen I) :
    Start I (R+T) (U+U') (V+V') := by
  obtain ⟨A,h,h₀,h₁⟩ := hr
  obtain ⟨E,g,g₀,g₁⟩ := ht
  exact ⟨_,h.add g ho,fun _ hp => congrArg₂ (· + ·) (h₀ hp) (g₀ hp),fun _ hp => congrArg₂ (· + ·) (h₁ hp) (g₁ hp)⟩

lemma sub (hr : Start I R U V) (ht : Start I T U' V') (ho : IsOpen I) :
    Start I (R-T) (U-U') (V-V') := by
  obtain ⟨A,h,h₀,h₁⟩ := hr
  obtain ⟨E,g,g₀,g₁⟩ := ht
  exact ⟨_,h.sub g ho,fun _ hp => congrArg₂ (· - ·) (h₀ hp) (g₀ hp),fun _ hp => congrArg₂ (· - ·) (h₁ hp) (g₁ hp)⟩

lemma neg (hr : Start I R U V) (ho : IsOpen I) : Start I (-R) (-U) (-V) := by
  have h : Start I 0 0 0 := ⟨_,empty _,fun _ _ => rfl,fun _ _ => rfl⟩
  simpa only [zero_sub] using h.sub hr ho

lemma mul (hr : Start I R U V) (ht : Start I T U' V') (ho : IsOpen I) :
    Start I (R*T) (U*U') (U*V'+V*U') := by
  obtain ⟨A,h,h₀,h₁⟩ := hr
  obtain ⟨E,g,g₀,g₁⟩ := ht
  refine ⟨_,h.mul g ho,?_,?_⟩
  · rw [conv_zero]; exact fun _ hp => congrArg₂ (· * ·) (h₀ hp) (g₀ hp)
  rw [conv_succ A E 0,conv_zero]
  exact fun _ hp => congrArg₂ (· + ·) (congrArg₂ (· * ·) (h₀ hp) (g₁ hp))
    (congrArg₂ (· * ·) (h₁ hp) (g₀ hp))

end Start

end Corner.ShapePeel
