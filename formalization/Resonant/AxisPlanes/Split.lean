module
public import Resonant.PairGaps.Bounds

@[expose] public noncomputable section
namespace Corner.AxisPlanes
open Set Filter Topology MeasureTheory Metric
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000
open MovingJet RadialJet BlockSpeed
variable {k n m j l : ℕ} {x y u w : E k} {Φ Ψ : E k → ℝ} {F G Q : E k → E k}
    {a b c d s t r A B C H ε δ η ρ p : ℝ} {J K : E k →L[ℝ] E k} {tor : Bool}
open PairAxes CircleFrame PhaseFiber
variable {D E₀ : PairAxes.Two} {U₀ : Axes k m n}
    {θ φ : E 1} {v w₀ : E 3} {ξ η : E 4} {u₁ u₂ : E 2} {R : ℝ}
    {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

def flip (D : PairAxes.Two) : PairAxes.Two where
  split := D.split.trans (ContinuousLinearEquiv.prodComm ℝ _ _)
  norm x := (D.norm x).trans (add_comm ..)

lemma flip_fst (D : PairAxes.Two) : (flip D).fst = D.snd := rfl
lemma flip_snd (D : PairAxes.Two) : (flip D).snd = D.fst := rfl

lemma flip_join (D : PairAxes.Two) (x y : E 2) : (flip D).join x y = D.join y x := rfl

lemma flip_field (D : PairAxes.Two) (B C : ℝ) :
    PairCubic.field (flip D) B C = PairCubic.field D B C := rfl

def join (U : Axes k m n) (L : Z →L[ℝ] E m) (M : Z →L[ℝ] E n) : Z →L[ℝ] E k :=
  U.split.symm.toContinuousLinearMap.comp (L.prod M)

lemma join_apply (U : Axes k m n) (L : Z →L[ℝ] E m) (M : Z →L[ℝ] E n) (x : Z) :
    join U L M x = U.join (L x) (M x) := rfl

lemma smooth_join {f : Z → E m} {g : Z → E n} (U : Axes k m n)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (fun z => U.join (f z) (g z)) :=
  U.split.symm.contDiff.comp (hf.prodMk hg)

lemma inner_join (U : Axes k m n) (x : E k) (y : E m) (z : E n) :
    ⟪x,U.join y z⟫ = ⟪U.fst x,y⟫ + ⟪U.snd x,z⟫ := by
  rw [U.pairing,U.left,U.right]

lemma add (U : Axes k m n) (x₁ x₂ : E m) (y₁ y₂ : E n) :
    U.join x₁ y₁ + U.join x₂ y₂ = U.join (x₁+x₂) (y₁+y₂) := by
  apply U.ext <;> simp

lemma ip (U : Axes k m n) (x₁ x₂ : E m) (y₁ y₂ : E n)
    (he : U.join x₁ y₁ = U.join x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ :=
  Prod.mk.inj (U.split.symm.injective he)

lemma bij {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (hf : Module.finrank ℝ T = 4) {L : T →L[ℝ] E 4} (hi : ∀ x, L x = 0 → x = 0) :
    Function.Bijective L := by
  have h : Function.Injective L := (injective_iff_map_eq_zero L).mpr hi
  exact ⟨h,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := L.toLinearMap) (by simpa [E] using hf)).mp h⟩

end Corner.AxisPlanes
