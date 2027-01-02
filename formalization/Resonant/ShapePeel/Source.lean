module
public import Resonant.ShapePotential.Parity
public import Resonant.ShapeTail.Value
public import Resonant.NormalODE.Local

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

def Symbolic (I : Set ℝ) (U : Profile) := ∃ m, Growing I m U

namespace Symbolic

lemma zero (I : Set ℝ) : Symbolic I 0 := ⟨0,Growing.zero _ _⟩

lemma restrict (hu : Symbolic I U) (hk : K ⊆ I) : Symbolic K U := by
  obtain ⟨m,hm⟩ := hu
  exact ⟨m,hm.both.restrict (prod_mono hk (subset_univ _)),fun _ hr => hm.periodic _ (hk hr)⟩

lemma size (hu : Symbolic I U) (d : ShapeSlide.Domain I K) : Size K 0 (read U) := by
  obtain ⟨m,hm⟩ := hu
  exact ShapePotential.read_size d (hm.mono (Int.self_le_toNat m))

lemma add (hu : Symbolic I U) (hv : Symbolic I V) (ho : IsOpen I) : Symbolic I (U+V) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  exact ⟨max m n,(hm.mono (le_max_left ..)).add (hn.mono (le_max_right ..)) ho⟩

lemma sub (hu : Symbolic I U) (hv : Symbolic I V) (ho : IsOpen I) : Symbolic I (U-V) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  exact ⟨max m n,(hm.mono (le_max_left ..)).sub (hn.mono (le_max_right ..)) ho⟩

lemma mul (hu : Symbolic I U) (hv : Symbolic I V) (ho : IsOpen I) : Symbolic I (U*V) := by
  obtain ⟨m,hm⟩ := hu
  obtain ⟨n,hn⟩ := hv
  exact ⟨_,hm.mul hn ho⟩

end Symbolic

def sample (A : ℕ → Profile) (n : ℕ) : ShapeOrder.Family :=
  fun q p => ∑ i ∈ Finset.range n, q.2^i * A i (q.1,p.2) p.1

lemma sample_zero (A : ℕ → Profile) : sample A 0 = 0 := by ext; simp [sample]

lemma sample_more (A : ℕ → Profile) (n : ℕ) :
    sample A (n+1) = sample A n + step^n * read (A n) := by
  ext; simp [sample,Finset.sum_range_succ,step,ShapePotential.read]

lemma sample_tail (A : ℕ → Profile) (n : ℕ) :
    sample A (n+1) = read (A 0) + step * sample (fun i => A (i+1)) n := by
  ext q p
  simp only [sample,Finset.sum_range_succ',Pi.add_apply,Pi.mul_apply,step,ShapePotential.read,pow_zero,one_mul,
    Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- Taylor expansion on the logarithmic strip, with a polynomial weight for each remainder. -/
structure Source (I : Set ℝ) (R : ShapeOrder.Family) (A : ℕ → Profile) : Prop where
  reg : ∀ n, Symbolic I (A n)
  rem : ∀ ⦃K⦄, ShapeSlide.Domain I K → ∀ n, Size K n (R - sample A n)

lemma Source.size (hr : Source I R A) (d : ShapeSlide.Domain I K) : Size K 0 R := by
  simpa only [sample_zero,sub_zero] using hr.rem d 0

lemma Source.restrict (hr : Source I R A) (ho : IsOpen I) (hk : K ⊆ I) :
    Source K R A :=
  ⟨fun n => (hr.reg n).restrict hk,fun _ d => hr.rem ⟨ho,d.compact,d.inside.trans hk⟩⟩

lemma Source.add (hr : Source I R A) (ht : Source I T E) (ho : IsOpen I) :
    Source I (R+T) (A+E) := by
  refine ⟨fun n => (hr.reg n).add (ht.reg n) ho,fun K d n => ?_⟩
  have he : sample (A+E) n = sample A n + sample E n := by
    ext; simp [sample,mul_add,Finset.sum_add_distrib]
  rw [he,add_sub_add_comm]
  exact (hr.rem d n).add (ht.rem d n)

lemma Source.sub (hr : Source I R A) (ht : Source I T E) (ho : IsOpen I) :
    Source I (R-T) (A-E) := by
  refine ⟨fun n => (hr.reg n).sub (ht.reg n) ho,fun K d n => ?_⟩
  have he : sample (A-E) n = sample A n - sample E n := by
    ext; simp [sample,mul_sub,Finset.sum_sub_distrib]
  rw [he,sub_sub_sub_comm]
  exact (hr.rem d n).sub (ht.rem d n)

end Corner.ShapePeel
