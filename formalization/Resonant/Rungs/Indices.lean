module
public import Resonant.Rungs.Span

@[expose] public noncomputable section
namespace Corner.Rungs
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {P Q : Problem S} {R : Resolution P} {D : Resolution Q}
  {u w y : graph S.A} {A B T : Op S} {k i j n m : ℕ}
  {a b c h s t C K r δ ρ ε : ℝ} {M : Cylinder} {v : Normal} {L : Levels}
open Strip Rayleigh
variable {q p : Meridian.Index} {l : ℤ} {σ : Bool} {f g : Wave}
  {δ₀ γ η d z x : ℝ} {W : Submodule ℂ (graph S.A)}


def bulk (v : Normal) (M : Cylinder) (h : ℝ) (n : ℕ) :=
  -v.a + (meridianK M h n)^2

def band (n : ℕ) (i : Fin (2*n+1)) : Meridian.Index := (0, (i.val:ℤ)-n)

lemma distinct (n : ℕ) : Function.Injective (band n) := by
  intro i j h
  apply Fin.ext
  simp only [band,Prod.mk.injEq] at h
  omega

lemma bounded (i : Fin (2*n+1)) : (band n i).2.natAbs ≤ n := by
  simp only [band]
  omega

lemma includes (q : Meridian.Index) (h₁ : q.1 = 0) (h₂ : q.2.natAbs ≤ n) :
    q ∈ range (band n) := by
  let i : Fin (2*n+1) := ⟨(q.2+n).toNat,by omega⟩
  refine ⟨i,Prod.ext h₁.symm ?_⟩
  dsimp [band,i]
  omega

lemma Ground.level (G : Ground v S γ) (hq : q.1 = 0) (M : Cylinder) (h : ℝ) :
    symbol S M h q = bulk v M h q.2.natAbs := by
  simp only [symbol,hq,G.bottom,bulk,meridianK,mul_pow]
  rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,sq_abs]

lemma bulk_mono (v : Normal) (M : Cylinder) (h : ℝ) : Monotone (bulk v M h) := by
  intro i j hij
  simp only [bulk,meridianK,mul_pow]
  gcongr

lemma Ground.small (G : Ground v S γ)
    (ht : symbol S M h q < min γ (bulk v M h n)) :
    q.1 = 0 ∧ q.2.natAbs < n := by
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht
  have he : q.1 = 0 := by
    by_contra hq
    exact h₁.not_ge ((G.gap _ hq).trans (le_add_of_nonneg_right (sq_nonneg _)))
  rw [G.level he] at h₂
  exact ⟨he,lt_of_not_ge fun hi => h₂.not_ge (bulk_mono _ _ _ hi)⟩

lemma upper_index (n : ℕ) (σ : Bool) : modeIndex n σ - 1 < 2*n+1 := by
  unfold modeIndex
  split_ifs <;> omega

lemma lower_index (n : ℕ) (σ : Bool) : 2*n+1 ≤ modeIndex (n+1) σ - 1 := by
  cases σ <;> simp [modeIndex]
  omega

end Corner.Rungs
