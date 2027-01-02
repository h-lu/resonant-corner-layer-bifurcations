module
public import Resonant.Meridian.Stabilize

@[expose] public noncomputable section
namespace Corner.Meridian
open Set Filter Topology MeasureTheory
open scoped ContDiff Classical ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 350000
variable {f g w u : Wave} {U V W : WaveJet} {M : Cylinder} {v : Normal}
  {a b c h z x t ε : ℝ} {s : ℂ} {i j k m n : ℕ} {p q : ℝ × ℝ}

variable {y y' w₀ : H}
variable {F G : Line} {d e : ℝ → ℂ} {l r : ℤ}
variable {L : Ladder}
variable {S : Scale} {A : Weight}
variable {u₀ u₁ : graph A} {v₀ v₁ : graph S.A}
variable {P : Problem S}


def lowPart (S : Scale) (I : Finset Index) (u : graph S.A) :=
  ∑ q ∈ I, projectionCoeff S q u • basisFn S.L q

lemma lowPart_rapid (I : Finset Index) (u : graph S.A) : rapidWave (lowPart S I u) :=
  sum_rapid I fun q _ => smul_rapid (test S.L q) _

lemma lowPart_rep (I : Finset Index) (u : graph S.A) :
    Rep (∑ q ∈ I, projectionCoeff S q u • vector S.L q) (lowPart S I u) :=
  Rep.sum _ fun q _ => (vector_rep S.L q).smul _

lemma apply_block (I : Finset Index) (u : graph S.A) :
    block S I u = dual S (rep (lowPart S I u)) := by
  rw [← (lowPart_rep I u).val,map_sum]
  simp only [block,sum_apply,dyad_apply,projectionCoeff,map_smul]

def Ready (T : Op S) := ∀ u : graph S.A, ∀ f, rapidWave f →
  T u = dual S (rep f) → ∃ g, rapidWave g ∧ Rep (J S.A u) g

lemma ready_regular (P : Problem S)
    (h : ∀ a c I, Strong (adjust S P.T a c I) → Ready (adjust S P.T a c I)) :
    Regular P := by
  intro a u f hf hu
  obtain ⟨c,_,I,hI⟩ := P.stabilize a
  refine h a c I hI u _ (add_rapid hf (smul_rapid (lowPart_rapid I u) (c:ℂ))) ?_
  rw [← ((read (mem hf)).add ((read (mem (lowPart_rapid I u))).smul (c:ℂ))).val]
  change P.T u + ((-a:ℝ):ℂ) • dual S (J S.A u) + (c:ℂ) • block S I u = _
  rw [hu,Complex.ofReal_neg,neg_smul,apply_block,map_add,map_smul]
  abel


end Corner.Meridian
