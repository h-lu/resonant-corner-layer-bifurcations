module
public import Resonant.PairLocation.Residual

@[expose] public noncomputable section
namespace Corner.PairLocation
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
open SlowScale PairRegime
variable {u : ι → Item} {z : Item}
variable {ξ η : E 4} {X Y : ι → E 4} {v : Item}

structure Parts (R : Regime ι) (u : ι → Item) (f g : ι → ℝ) : Prop where
  family : PairRegime.Family R u
  dec : Decides R
  first : Cost R false f
  second : Cost R false g
  nonneg : ∀ᶠ i in R.l, 0 ≤ f i ∧ 0 ≤ g i
  left : Cost R true (fun i => eqn (u i) (f i) (g i) * f i)
  right : Cost R true (fun i => eqn (u i) (g i) (f i) * g i)

lemma Parts.swap (h : Parts R u f g) : Parts R u g f :=
  ⟨h.family,h.dec,h.second,h.first,h.nonneg.mono fun _ hi => hi.symm,h.right,h.left⟩

lemma parts (h : PairRegime.Family R u) (hd : Decides R)
    (hx : ∀ᶠ i in R.l, X i ∈ EndCriteria.roots (u i).W (u i).r) :
    Parts R u (fun i => fst (u i) (X i)) (fun i => snd (u i) (X i)) := by
  have hc := (slow h hx).cost
  have hr := (Isolate.norm_cost (residual h hx)).mul_left (Cost.const R 2)
  refine ⟨h,hd,Cost.of_le hc ?_,Cost.of_le hc ?_,
    Eventually.of_forall fun _ => ⟨norm_nonneg _,norm_nonneg _⟩,Cost.of_le hr ?_,Cost.of_le hr ?_⟩
  · exact Eventually.of_forall fun i => by
      simpa only [fst,norm_norm] using (u i).D.bound₁ (X i)
  · exact Eventually.of_forall fun i => by
      simpa only [snd,norm_norm] using (u i).D.bound₂ (X i)
  · exact Eventually.of_forall fun i => (first (u i) (X i)).trans (Real.le_norm_self _)
  · exact Eventually.of_forall fun i => (second (u i) (X i)).trans (Real.le_norm_self _)

end Corner.PairLocation
