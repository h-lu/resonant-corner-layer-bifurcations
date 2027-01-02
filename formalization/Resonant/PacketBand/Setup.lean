module
public import Resonant.PacketTrace.Coefficients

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

abbrev Param (X₀ : Type) := X₀ × ℝ
abbrev Args (X₀ : Type) (N : ℕ) := (X₀ × ℝ) × E N

def Regular (B : Sheet N) (P : Set X₀) (a : Args X₀ N → ℝ) :=
  ∀ b ∈ (P ×ˢ Icc (0:ℝ) 1) ×ˢ B.D, ContDiffAt ℝ ∞ a b

structure Amp (B : Sheet N) (P : Set X₀) (J : Set (E N)) (a : Args X₀ N → ℝ) : Prop where
  reg : Regular B P a
  support : ∀ z y, y ∉ J → a (z,y) = 0

def Phase (B : Sheet N) (P : Set X₀) (S : X₀ × E N → ℝ) :=
  ∀ z ∈ P ×ˢ B.D, ContDiffAt ℝ ∞ S z

def osc (S : Field N) (h θ : ℝ) (y : E N) := cos (S y/h + θ)
def test (f S : Field N) (h θ : ℝ) (y : E N) := f y * osc S h θ y
def packet (a : Args X₀ N → ℝ) (S : X₀ × E N → ℝ)
    (p : X₀) (t h θ : ℝ) :=
  test (fun y => a ((p,t),y)) (fun y => S (p,y)) h θ

lemma Phase.fixed (hs : Phase B P S) (hp : z₀ ∈ P) : Smooth B.D (fun y => S (z₀,y)) :=
  fun y hy => (hs _ ⟨hp,hy⟩).comp (f := fun y => (z₀,y)) y
    (contDiffAt_const.prodMk contDiffAt_id)

lemma Regular.fixed (ha : Regular B P a₀) (hp : z₀ ∈ P) (ht : t ∈ Icc (0:ℝ) 1) :
    Smooth B.D (fun y => a₀ ((z₀,t),y)) :=
  fun y hy => (ha _ ⟨⟨hp,ht⟩,hy⟩).comp (f := fun y => ((z₀,t),y)) y
    (contDiffAt_const.prodMk contDiffAt_id)

lemma osc_smooth (hs : Smooth D f) (h θ : ℝ) : Smooth D (osc f h θ) :=
  fun y hy => Real.contDiff_cos.contDiffAt.comp y
    (((hs y hy).div_const h).add contDiffAt_const)

lemma smooth (hf : Smooth D f) (hg : Smooth D g) (h θ : ℝ) :
    Smooth D (test f g h θ) := fun y hy => (hf y hy).mul (osc_smooth hg h θ y hy)

lemma Regular.smooth (ha : Regular B P a₀) (hs : Phase B P S)
    (hp : z₀ ∈ P) (ht : t ∈ Icc (0:ℝ) 1) (h θ : ℝ) :
    Smooth B.D (packet a₀ S z₀ t h θ) :=
  PacketBand.smooth (ha.fixed hp ht) (hs.fixed hp) _ _

end Corner.PacketBand
