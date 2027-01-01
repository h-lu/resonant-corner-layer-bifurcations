module
public import Resonant.SlowScale.Cancel

@[expose] public noncomputable section
namespace Corner.PairRegime
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open Away Isolate
variable {ι κ : Type} {R : Regime ι} {S : Regime κ} {f g q : ι → ℝ}
  {v₀ : ι → E k} {b₀ : Bool} {i₀ : κ → ι}
open SlowScale

structure Item where
  D : PairAxes.Two
  a : ℝ
  B : ℝ
  C : ℝ
  t : ℝ
  r : ℝ
  ε : ℝ
  Φ : E 4 → ℝ
  W : E 4 → E 4
  F : E 4 → E 4

namespace Item
variable (z : Item)

def speed := DilateField.sign z.a z.t
def field := PairCubic.field z.D z.B z.C
def model := DilateField.base z.field z.speed
def axis := Real.sqrt (2*z.a/z.B)
def mixed := Real.sqrt (2*z.a/|z.B+z.C|)
def result := EndCriteria.Reduced z.Φ z.W true z.t z.r z.B z.C

structure Valid : Prop where
  pos : 0 < z.a
  first : 0 < z.B
  plus : z.B+z.C ≠ 0
  minus : z.B-z.C ≠ 0
  time : z.t ≠ 0
  radius : 0 < z.r
  data : DilateField.Data z.Φ z.W z.F z.model z.r z.ε

end Item

structure Family (R : Regime ι) (u : ι → Item) : Prop where
  valid : ∀ᶠ i in R.l, (u i).Valid
  a : Slow R (fun i => (u i).a)
  ai : Slow R (fun i => (u i).a⁻¹)
  B : Slow R (fun i => (u i).B)
  C : Slow R (fun i => (u i).C)
  Bi : Slow R (fun i => (u i).B⁻¹)
  plus : Slow R (fun i => ((u i).B+(u i).C)⁻¹)
  minus : Slow R (fun i => ((u i).B-(u i).C)⁻¹)
  radius : Cost R true (fun i => (u i).r⁻¹)
  error : Cost R true (fun i => (u i).ε)

variable {u : ι → Item} {z : Item}

lemma Family.pull (h : Family R u) (ht : Tendsto i₀ S.l R.l)
    (he : ∀ i, S.h i = R.h (i₀ i)) : Family S (fun i => u (i₀ i)) :=
  ⟨ht.eventually h.valid,h.a.pull ht he,h.ai.pull ht he,h.B.pull ht he,h.C.pull ht he,
    h.Bi.pull ht he,h.plus.pull ht he,h.minus.pull ht he,
    RankOne.pull (σ := i₀) h.radius ht he,RankOne.pull (σ := i₀) h.error ht he⟩

def Criterion := ∀ {ι : Type} {R : Regime ι} {u : ι → Item}, Family R u → ∀ᶠ i in R.l, (u i).result

end Corner.PairRegime
