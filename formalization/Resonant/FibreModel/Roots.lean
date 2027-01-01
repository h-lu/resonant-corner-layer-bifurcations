module
public import Resonant.FibreModel.SpinTerms
public import Resonant.PacketParts.Band
public import Resonant.PacketParts.Parts
public import Resonant.StaticRoot.Fit
public import Resonant.StaticRoot.Band
public import Resonant.BandRank.Gap
public import Resonant.BandRank.Reduction

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.PacketParts.Band
namespace Corner.PacketParts
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open PacketSpace (band)
open CenterRank (single)
variable {V W Z : Packet 1} {j₀ : ℕ} {e₀ : Fin j₀ → Packet 1}
  {y₀ : E k} {z₀ : E j₀} {q : Fin r → ℕ} {T₀ : ∀ l, Fin (q l) → Packet 1}

lemma axial_square (M : Fin r → Cylinder) (h : ℝ) (l : Fin r) (u : Packet r) :
    axial_packetSquare (single (M l)) h (take l u) = take l (axial_packetSquare M h u) := rfl

lemma axial_inverse (P : Packets.System v M h) (he : MFrame v M h A e)
    (h₀ : MFrame v (single (M l)) h A e₀)
    (hx : packetSum e₀ z₀ = take l (packetSum e x))
    (hy : AxialModelInverseSquare v M h e x y) :
    AxialModelInverseSquare v (single (M l)) h e₀ z₀ (take l y) := by
  refine ⟨take_real hy.1 _,take_perp P he h₀ hy.1 hy.2.1,fun W hw hp => ?_⟩
  rw [hx,axial_square,← put_form v M h l,← put_pair,hy.2.2 _ (put_real hw) (put_perp P he h₀ hw hp)]
end Corner.PacketParts

-- Fibre-weighted version of Resonant.PacketParts.Parts
namespace Corner.PacketParts
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open PacketSpace (band)
open CenterRank (single)
variable {V W Z : Packet 1} {j₀ : ℕ} {e₀ : Fin j₀ → Packet 1}
  {y₀ : E k} {z₀ : E j₀} {q : Fin r → ℕ} {T₀ : ∀ l, Fin (q l) → Packet 1}
variable {D : ∀ l, E k →L[ℝ] E (q l)} {J : ℕ → ℝ}
namespace Split
variable (H : Split v M h A e T₀ D)
include H

lemma axial_coefficients (hj : AxialModelCoefficients v M h e x J) :
    ∃ Z : Fin r → ℕ → ℝ, (∀ l, AxialModelCoefficients v (single (M l)) h (T₀ l) (D l x) (Z l)) ∧
      J 3 = ∑ l, Z l 3 ∧ J 4 = ∑ l, Z l 4 := by
  obtain ⟨_,_,_,h₃,y,hy,h₄⟩ := hj
  let u := packetSum e x
  let f := axial_packetSquare M h u
  let Z (l : Fin r) : ℕ → ℝ
    | 2 => packetForm v (single (M l)) h (take l u) (take l u)/2
    | 3 => packetPair (take l f) (take l u)/3
    | 4 => -packetPair (take l f) (take l y)/2
    | _ => 0
  refine ⟨Z,fun l => ⟨rfl,rfl,?_,?_,take l y,
    axial_inverse H.system.some H.frame (H.piece l) (H.read l x) hy,?_⟩,?_,?_⟩
  · rw [H.read]; rfl
  · rw [H.read]; rfl
  · rw [H.read]; rfl
  · change J 3 = ∑ l, packetPair (take l f) (take l u)/3
    rw [h₃,total,Finset.sum_div]
  change J 4 = ∑ l, -packetPair (take l f) (take l y)/2
  rw [h₄,total,← Finset.sum_neg_distrib,Finset.sum_div]
end Split
end Corner.PacketParts

-- Fibre-weighted version of Resonant.StaticRoot.Fit
namespace Corner.StaticRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Isolate
open JetEnergy BandTransfer Coverage
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {a b c h t K L L₀ J T S d ε : ℝ} {I : Set ℝ} {x y : E k}
  {F G : E k → E k} {Φ : E k → ℝ} {e : Fin k → Packet r} {A : ChartData B k}
  {ι : Type} {R : Regime ι} {α θ δ : ι → ℝ} {S₀ : ι → Set ℝ}
  {A₀ : ι → ChartData B k} {e₀ : ι → Fin k → Packet r}

def AxialFits (v : Normal) (M : Fin r → Cylinder) (h : ℝ) (e : Fin k → Packet r)
    (d ε : ℝ) :=
  ∃ Φ, BallZero.Strong Φ (h ^ d) ∧
    ∀ x : E k, ‖x‖ ≤ 1 → ∀ j : ℕ → ℝ, AxialModelCoefficients v M h e x j →
      |j 2| ≤ ε ∧ |j 3| ≤ ε ∧ |j 4 - Φ x| ≤ ε
end Corner.StaticRoot

-- Fibre-weighted version of Resonant.StaticRoot.Band
namespace Corner.StaticRoot
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 460000
open Physical Nonlinear Folds Reduce Cluster Away Isolate
open JetEnergy BandTransfer Coverage
variable {N k n m r : ℕ} {B : Base N} {β : Weight B} {U : Family N}
  {v : Normal} {D : Set (E N)} {P : Feet N r} {M : Fin r → Cylinder}
  {a b c h t K L L₀ J T S d ε : ℝ} {I : Set ℝ} {x y : E k}
  {F G : E k → E k} {Φ : E k → ℝ} {e : Fin k → Packet r} {A : ChartData B k}
  {ι : Type} {R : Regime ι} {α θ δ : ι → ℝ} {S₀ : ι → Set ℝ}
  {A₀ : ι → ChartData B k} {e₀ : ι → Fin k → Packet r}

def AxialGood (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) (α θ : ι → ℝ)
    (k : ℕ) (d : ℝ) :=
  ∀ K : ℝ, ∀ᶠ i in R.l, ∀ e : Fin k → Packet r, MFrame v M (R.h i) (levels α θ i) e →
    AxialFits v M (R.h i) e d (R.h i ^ K)
end Corner.StaticRoot

-- Fibre-weighted version of Resonant.BandRank.Gap
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open Centers (admissible)
open PacketSpace (band)
variable {q : Fin r → ℕ}
open Away
open SlowScale (Decides)
variable {ι : Type} {R : Regime ι} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}

def AxialRequired (R : Regime ι) (v : Normal) (M : Fin r → Cylinder) :=
  ∀ T k, Minimum R v M T k → ∃ d, StaticRoot.AxialGood R v M (left R T) (right R T) k d
end Corner.BandRank

-- Fibre-weighted version of Resonant.BandRank.Reduction
namespace Corner.BandRank
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open Module
variable {r k n j m i p : ℕ} {v : Normal} {M : Fin r → Cylinder} {Y : Cylinder}
  {L : Levels} {ψ : Traveling} {h a b c t ε K J T S δ : ℝ} {A : Set ℝ}
  {e : Fin k → Packet r} {u w y z : Packet r} {x : E k} {f g : Wave}
  {P : Packets.System v M h} {l : Fin r} {d : ℤ} {μ : ℂ}
open Centers (admissible)
open PacketSpace (band)
variable {q : Fin r → ℕ}
open Away
open SlowScale (Decides)
variable {ι : Type} {R : Regime ι} {L₀ : Fin r → Levels} {ψ₀ : Fin r → Traveling}
variable {N : ℕ} {D : Set (E N)} {U : Family N} {d₀ : Data N}
  {P₀ : Feet N r} {β : Field N}

def AxialSufficient (v : Normal) (M : Fin r → Cylinder) :=
  ∀ R : Regime ℝ, R.l.NeBot → Decides R → AxialRequired R v M
end Corner.BandRank
