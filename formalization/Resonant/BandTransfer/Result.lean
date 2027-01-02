module
public import Resonant.BandTransfer.Fixed

@[expose] public noncomputable section
namespace Corner.BandTransfer
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce Cluster
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Cluster.Spectrum β U h} {T : Frame B k} 
variable {Z : Frame B k} {M : MatrixR k} {W : E k → X B} {G : E k → E k}
variable {y₁ y₂ b₁ : XC B} {ζ ζ' : ComplexAmp k} {K : Op B}
variable  {e : Fin k → Field N} {φ₁ : E N → ℂ}
    {C : ClusterChart N k} {F : ComplexGraph N k}
variable {A₀ : ChartData B k} {L L₀ : ℝ}

open Away Isolate
variable {ι : Type} {R : Regime ι} {Λ δ τ : ι → ℝ}
    {V W₀ Q : ι → X B} {T₀ : ι → Frame B k} {D₀ : ι → MatrixR k}
    {P₁ : ι → Cluster.System B k} {ξ₀ : ι → E k} {A₁ : ι → ChartData B k} {S₀ : ι → Set ℝ}
    {Y Y' : Type} [NormedAddCommGroup Y] [NormedAddCommGroup Y'] {f₁ f₂ f₃ f₄ : ι → Y}
open RayEnergy
open JetEnergy
variable {r₀ : ℕ} {𝓜 : Fin r₀ → Cylinder} {𝓔 : Fin k → Packet r₀} {ν₀ : Normal}
open Crossing Up
open StaticFrames Coverage
variable {D : Set (E N)} {P₀ : Feet N r₀} {α θ : ι → ℝ} {e₀ : ι → Fin k → Packet r₀} {b₀ : ι → Fin k → Field N} {S : ℝ}

abbrev Index := ℝ × ℝ × ℝ

def bands (v : Normal) (M : Fin r₀ → Cylinder) (S L : ℝ) (k : ℕ) : Regime Index :=
  RankOne.across small (fun h => {p : ℝ × ℝ | Window v M S L k h p.1 p.2})

lemma valid (v : Normal) (M : Fin r₀ → Cylinder) (S L : ℝ) (k : ℕ) :
    Valid (bands v M S L k) v M S L k (fun i => i.2.1) (fun i => i.2.2) :=
  RankOne.over_iff.mpr (Eventually.of_forall fun _ _ hi => hi)

lemma ranks {p : ℕ → Index → Prop} {rank : ℕ}
    (h : ∀ k ≤ rank, ∀ᶠ i in (bands ν₀ 𝓜 S L k).l, p k i) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ a t k, -S < a ∧ t < S ∧ k ≤ rank ∧ IsBand ν₀ 𝓜 h a t L k →
      p k (h,a,t) := by
  have ht := (eventually_all_finite (finite_Iic rank)).mpr fun k hk =>
    RankOne.over_iff.mp (h k hk)
  exact ht.mono fun h hi a t k ha => hi k ha.2.2.1 (a,t) ⟨ha.1,ha.2.1,ha.2.2.2⟩

theorem transfer (H : Input ν₀ D U P₀ 𝓜 β S) :
    Transfer ν₀ B.d D U P₀ 𝓜 β.field := by
  refine ⟨S,H.pos,fun L hL rank => ?_⟩
  choose e C h using fun k => fixed H hL (valid ν₀ 𝓜 S L k)
  refine ⟨fun h a t k => e k (h,a,t),fun h a t k => C k (h,a,t),?_,?_,fun r _ => ⟨?_,?_⟩⟩
  · exact ranks (p := fun k i => TransferAt ν₀ B.d U 𝓜 β.field i.1 i.2.1 i.2.2 k (e k i) (C k i))
      (fun k _ => (h k).1)
  · intro j K _
    refine ⟨1,one_pos,?_⟩
    simp only [_root_.one_mul]
    exact ranks (p := fun k i => TransferError ν₀ B.d D U P₀ 𝓜 β.field i.1 (e k i) (C k i) j (i.1 ^ K))
      (fun k _ => (h k).2.1 j K)
  · obtain ⟨T,hT,hs⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_all_finite (finite_Iic rank)).mpr (fun k _ => ((h k).2.2 r).1))).exists
    obtain ⟨T₀,hT₀,ht⟩ := ((eventually_gt_atTop (0:ℝ)).and
      ((eventually_all_finite (finite_Iic rank)).mpr hs)).exists
    exact ⟨T,hT,T₀,hT₀,ranks (p := fun k i => Corner.Covers ν₀ 𝓜 i.1 i.2.1 i.2.2 r →
      ClusterSlice B.d U β.field (density N) i.1 i.1 0 T T₀ (Icc i.2.1 i.2.2) (C k i)) ht⟩
  · intro K _
    refine ⟨1,one_pos,?_⟩
    simp only [_root_.one_mul]
    exact ranks (p := fun k i => Corner.Covers ν₀ 𝓜 i.1 i.2.1 i.2.2 r →
      EnergyError ν₀ B.d U 𝓜 β.field i.1 (e k i) (C k i) (i.1 ^ K) ∧
      TaylorMatch ν₀ B.d U 𝓜 β.field i.1 (e k i) (C k i) (i.1 ^ K))
        fun k _ => ((h k).2.2 r).2 K

end Corner.BandTransfer
