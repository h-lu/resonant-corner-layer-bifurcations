module
public import Resonant.PacketBand.Stable

@[expose] public noncomputable section
namespace Corner.PacketBand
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
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ} {q : DataSet B (h^2) V 1} {L M : ℝ} {U : Family N}
variable {A : SurfaceSpec.Expansion s} {E₀ : Finset ℕ} {θ : ℝ} {k : ℕ}
open Real (cos sin)
open scoped Real
variable {X₀ : Type} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] {P : Set X₀}
  {J : Set (E N)} {a₀ b₀ : (X₀ × ℝ) × E N → ℝ} {S : X₀ × E N → ℝ} {z₀ : X₀}

def Divide (B : Sheet N) (P : Set X₀) (J : Set (E N)) (den : Args X₀ N → ℝ) :=
  ∀ b ∈ (P ×ˢ Icc (0:ℝ) 1) ×ˢ (B.D ∩ J), ContDiffAt ℝ ∞ den b ∧ den b ≠ 0

lemma Amp.quotient (ha : Amp B P J a₀) (hj : IsClosed J) (hd : Divide B P J b₀) :
    Amp B P J (a₀ / b₀) := by
  constructor
  · intro z hz
    by_cases hm : z.2 ∈ J
    · obtain ⟨hr,hn⟩ := hd z ⟨hz.1,hz.2,hm⟩
      exact (ha.reg z hz).div hr hn
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [continuousAt_snd.eventually (hj.isOpen_compl.eventually_mem hm)] with p hp
    rw [Pi.div_apply,show a₀ p = 0 from ha.support p.1 p.2 hp,zero_div]
  · intro z y hy
    rw [Pi.div_apply,ha.support _ _ hy,zero_div]

def Separates (A : SurfaceSpec.Expansion s) (S : X₀ × E N → ℝ) (J : Set (E N))
    (den : Args X₀ N → ℝ) (p : X₀) (h M : ℝ) (i : ℕ) (r : ℝ) :=
  r ∈ Icc (0:ℝ) 1 ∧ ∃ c : ℝ, |c| ≤ M ∧ ∀ y ∈ B.D ∩ J,
    den ((p,r),y) = c * (principal B.d ρ (fun y => S (p,y)) y - h^2 * A.val i)

lemma Divide.clear (hd : Divide B P J b₀) (ha : Amp B P J a₀) (hp : z₀ ∈ P)
    (he : Separates A S J b₀ z₀ h M i r) :
    ∃ c : ℝ, |c| ≤ M ∧ ∀ y ∈ B.D, a₀ ((z₀,r),y) =
      c * (principal B.d ρ (fun y => S (z₀,y)) y - h^2*A.val i) * (a₀/b₀) ((z₀,r),y) := by
  obtain ⟨hr,c,hc,he⟩ := he
  refine ⟨c,hc,fun y hy => ?_⟩
  rw [Pi.div_apply]
  by_cases hm : y ∈ J
  · rw [← he _ ⟨hy,hm⟩,mul_div_cancel₀ _ (hd _ ⟨⟨hp,hr⟩,hy,hm⟩).2]
  rw [ha.support _ _ hm,zero_div,mul_zero]

end Corner.PacketBand
