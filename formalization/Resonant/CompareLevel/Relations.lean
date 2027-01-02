module
public import Resonant.CompareLevel.Minimax

@[expose] public noncomputable section
namespace Corner.CompareLevel
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal} {W : Coeff N}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open TubeCost (Ready Params)
open TangentCost (trial)
open RayForm (amplitude)
variable {P : Params} {U : Family N} {τ : Collar B.d}
  {u₁ u₂ : Space B.hd} {k : ℕ}

def Test (B : Sheet N) (u : Space B.hd) (f : Field N) :=
  ClassicalField B.d f ∧ ⇑(J B.hd u) =ᵐ[volume.restrict B.d.Ω] f

lemma test (B : Sheet N) (hf : ClassicalField B.d f) : ∃ u, Test B u f := by
  obtain ⟨u,hu⟩ := Physical.classical B.hd (fun x hx => (hf.1 x hx).of_le (by decide))
  exact ⟨u,hf,by rw [J_val]; exact hu.1⟩

lemma Test.read (h : Test B u₁ f) : Represents u₁ (fieldJet f) := by
  obtain ⟨u,hu⟩ := Physical.classical B.hd (fun x hx => (h.1.1 x hx).of_le (by decide))
  have he : J B.hd u₁ = J B.hd u := Lp.ext (h.2.trans
    (show ⇑(J B.hd u) =ᵐ[volume.restrict B.d.Ω] f by rw [J_val]; exact hu.1).symm)
  rwa [J_inj B.hd he]

lemma Test.zero (B : Sheet N) : Test B 0 0 := by
  refine ⟨⟨fun _ _ => contDiffAt_const,by intro x hx e he; simp⟩,?_⟩
  rw [map_zero]
  exact Lp.coeFn_zero ..

lemma Test.add (h₁ : Test B u₁ f) (h₂ : Test B u₂ g) : Test B (u₁+u₂) (f+g) := by
  refine ⟨Reduce.plus_field h₁.1 h₂.1,?_⟩
  rw [map_add]
  exact (Lp.coeFn_add ..).trans (h₁.2.add h₂.2)

lemma Test.smul (h₁ : Test B u₁ f) (c : ℝ) : Test B (c • u₁) (c • f) := by
  refine ⟨Reduce.smul_field h₁.1 c,?_⟩
  rw [map_smul]
  exact (Lp.coeFn_smul ..).trans (h₁.2.fun_comp (c • ·))

def Lift (v : Normal) (B : Sheet N) (τ : Collar B.d) (χ : Line) (h : ℝ)
    (ξ : B.space) (u : Space B.hd) :=
  ∃ f, B.Reads ξ f ∧ Test B u (trial v τ B.D χ h f)

lemma compatible_lift (v : Normal) (B : Sheet N) (τ : Collar B.d) (χ : Line) (h : ℝ) :
    Compatible (Lift v B τ χ h) := by
  constructor
  · refine ⟨0,Surface.Rep.zero ..,?_⟩
    rw [show trial v τ B.D χ h 0 = 0 by ext; simp [trial,Compression.lift]]
    exact Test.zero B
  · rintro ξ u ζ w ⟨f,hξ,hu⟩ ⟨g,hζ,hw⟩
    refine ⟨f+g,Surface.Rep.add B.measurable hξ hζ,?_⟩
    rw [show trial v τ B.D χ h (f+g) = trial v τ B.D χ h f + trial v τ B.D χ h g by
      ext x; by_cases hx : x ∈ B.d.tube B.D (window B.d) <;>
        simp [trial,Compression.lift,hx,mul_add]]
    exact hu.add hw
  rintro ξ u ⟨f,hξ,hu⟩ c
  refine ⟨c • f,Surface.Rep.smul B.measurable hξ c,?_⟩
  rw [show trial v τ B.D χ h (c • f) = c • trial v τ B.D χ h f by
    ext x; by_cases hx : x ∈ B.d.tube B.D (window B.d) <;>
      simp [trial,Compression.lift,hx,mul_left_comm]]
  exact hu.smul c

end Corner.CompareLevel
