module
public import Resonant.Optic.Local

@[expose] public noncomputable section
namespace Corner.Optic
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
open Physical Outside
open SliceForm (tang tang_inner symmetry perp)
open Virial (divergence)
open Compression (window short)
variable {N n : ℕ} {d : Data N} {x y z e w : E N} {D : Set (E N)} {T : Collar d}
  {f g u p q V : Field N} {X Y : E N → E N} {χ η : Line} {v : Normal}
  {r t a b c h C ε δ : ℝ} {i j m : ℕ}
open Surface (C2 Sheet grad energy form op)
variable {B : Sheet N} {ρ : Field N} {ξ ζ : B.space} {l ℓ : ℝ}
open SurfaceSpec (DataSet bounded)
open SurfaceSpec (μ)
variable {s : DataSet B 1 0 ρ}
  {R : Model (N-1) ≃ₗᵢ[ℝ] E N} {p₀ q₀ ξ₀ : E (N-1)} {x₀ : E N}
  {Φ : E (N-1) → E N} {Ψ : E N → E (N-1)} {U : E N →L[ℝ] E (N-1)}
open RefBuild (coord_zero)
variable {Z : Base B ρ x₀}
open RayPath (spatial Symbol)
open WavePhase (Phase)
variable {A : Symbol n} {F : Phase A} {z₀ p₁ : E n}
open PacketTrace (mode normSq coeff)
open PacketBand (principal)
open Real (cos sin)
open scoped Real
variable {Q : Chart B ρ x₀}
variable {W : Window Q f}
open BandLeak (cut)
variable {P : SurfaceSpec.Expansion s}

structure Partition (B : Sheet N) (ρ : Field N) (I : Finset B.D) (χ : B.D → Field N) : Prop where
  localize : ∀ i : B.D, ∃ Q : Chart B ρ i.val, Window Q (χ i)
  unity : ∀ y ∈ B.D, ∑ i ∈ I, (χ i y)^2 = 1

theorem partition (s : DataSet B 1 0 ρ) :
    ∃ I : Finset B.D, ∃ χ, Partition B ρ I χ := by
  let H (i : B.D) : Chart B ρ i.val := Classical.choice (chart s i.property)
  have hb (i : B.D) : ∃ g : Field N, ContDiff ℝ ∞ g ∧ tsupport g ⊆ (H i).O ∧
      g i.val = 1 := by
    obtain ⟨g,hg,_,ht,he⟩ := WavePhase.cutoff (isCompact_singleton (x := i.val))
      (U := (H i).O) (by rintro _ rfl; exact (H i).domain.mem_nhds (H i).center)
    exact ⟨g,hg,ht,(he _ rfl).self_of_nhds⟩
  choose g hg ht he using hb
  let U (i : B.D) := {y | g i y ≠ 0}
  have hu (i) : IsOpen (U i) := isOpen_ne_fun (hg i).continuous continuous_const
  have hc : B.D ⊆ ⋃ i, U i := fun y hy => mem_iUnion.mpr
    ⟨⟨y,hy⟩,show g ⟨y,hy⟩ y ≠ 0 by rw [show g ⟨y,hy⟩ y = 1 from he _]; exact one_ne_zero⟩
  obtain ⟨I,hI⟩ := B.compact.elim_finite_subcover U hu hc
  let G (y : E N) := ∑ i ∈ I, g i y^2
  have hs : ContDiff ℝ ∞ G := ContDiff.sum (fun i _ => (hg i).pow 2)
  have hp (y) (hy : y ∈ B.D) : 0 < G y := by
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hI hy)
    obtain ⟨hi,hv⟩ := mem_iUnion.mp hi
    exact Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨i,hi,sq_pos_of_ne_zero hv⟩
  let b (y) := (Real.sqrt (G y))⁻¹
  have hr : Smooth B.D b := fun y hy =>
    (hs.contDiffAt.sqrt (hp y hy).ne').inv (Real.sqrt_pos.mpr (hp y hy)).ne'
  refine ⟨I,fun i => g i * b,fun i =>
    ⟨H i,fun _ hy => (hg i).contDiffAt.mul (hr _ hy),
      tsupport_mul_subset_left.trans (ht i)⟩,?_⟩
  intro y hy
  simp only [Pi.mul_apply,mul_pow,← Finset.sum_mul,b,inv_pow,Real.sq_sqrt (hp y hy).le]
  exact mul_inv_cancel₀ (hp y hy).ne'

end Corner.Optic
