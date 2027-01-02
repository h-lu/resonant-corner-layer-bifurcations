module
public import Resonant.Passage.Separated

@[expose] public noncomputable section
namespace Corner.Passage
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
open Rungs
variable {f₀ : ℕ → ℝ} {e g₀ B₀ p₀ τ D₀ : ℝ}


def box (h : ℝ) := Icc (-(h^3)) (h^3)

lemma box_mem : a ∈ box h ↔ |a| ≤ h^3 := abs_le.symm

lemma Fine.count_bound (H : Fine v M L c C h) (R : Azimuth.Spectrum v M h) :
    (R.val ⁻¹' box h).ncard ≤ 2 := by
  rcases (R.val ⁻¹' box h).eq_empty_or_nonempty with he|⟨i,hi⟩
  · simp [he]
  obtain ⟨n,σ,_,hn⟩ := H.covers R i
  have hf : |L h n 0 σ| ≤ h^3 := by rw [hn]; exact box_mem.mp hi
  have hz := (H.adjacent (H.cubic hf)).1
  have hh : ix n false ≠ ix n true := by rw [ix_low hz,ix_high hz]; omega
  rw [← Set.ncard_pair hh]
  apply Set.ncard_le_ncard _ ((finite_singleton _).insert _)
  intro j hj
  obtain ⟨k,τ,hk,he⟩ := H.covers R j
  have h₀ : |L h k 0 τ| ≤ h^3 := by rw [he]; exact box_mem.mp hj
  rw [← hk,H.unique hf h₀]
  cases τ <;> simp

lemma Fine.count (hv : Calibrated v) (H : Fine v M L c C h) :
    ∃ p ≤ 2, CCount v M h 0 (box h) p := by
  obtain ⟨R⟩ := Azimuth.spectrum hv H.valid
  refine ⟨_,H.count_bound R,?_⟩
  simpa using R.count 0 (box h) bddAbove_Icc

theorem Fine.law (hv : Calibrated v) (H : Fine v M L c C h) :
    LevelLaw v M L c C h := by
  refine ⟨H.labels,?_,fun n m hn => H.sharp n m (H.lift hn)⟩
  intro m hm
  rw [hm.resolve_left (by simp [H.plane])]
  exact H.count hv


end Corner.Passage
