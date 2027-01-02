module
public import Resonant.BoundaryJets.Orthogonal

@[expose] public noncomputable section
namespace Corner.BoundaryJets
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Physical Up Flatten
variable {N : ℕ} {d e : Data N} {x y z a n : E N} {u w f g p q : Field N}
  {i j k : ℕ} {ρ r s t C K ε : ℝ}
open Coast Mobile
variable {B : ℕ → Data N} {P Q F : ℕ → E N → E N} {Φ : E N → E N}
  {X : ℕ → E N} {Y W Z : ℕ → Field N} {b : Bool} {m l : ℕ}
  {M : Motion atTop B d P Q}

lemma compact_limit {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [FiniteDimensional ℝ Z] {A : ℕ → Z} (hb : ∀ᶠ i in atTop, ‖A i‖ ≤ C)
    (hz : ∀ {τ : ℕ → ℕ}, Tendsto τ atTop atTop → ∀ T, Tendsto (A ∘ τ) atTop (𝓝 T) → T = 0)
    (hε : 0 < ε) : ∀ᶠ i in atTop, ‖A i‖ ≤ ε := by
  by_contra hn
  have : ProperSpace Z := FiniteDimensional.proper ℝ Z
  have hf : ∃ᶠ i in atTop, A i ∈ closedBall 0 C ∩ {z : Z | ε ≤ ‖z‖} :=
    ((not_eventually.mp hn).and_eventually hb).mono fun _ hi =>
      ⟨mem_closedBall_zero_iff.mpr hi.2,(lt_of_not_ge hi.1).le⟩
  have hm := (isCompact_closedBall (0 : Z) C).inter_right
    (isClosed_le (continuous_const (y := ε)) continuous_norm)
  obtain ⟨T,hT,τ,hτ,he⟩ := hm.tendsto_subseq' hf
  have h := hz hτ.tendsto_atTop T he
  exact hε.not_ge (by simpa [h] using (show ε ≤ ‖T‖ from hT.2))

set_option synthInstance.maxHeartbeats 100000 in
lemma recover_two (M : Motion atTop B d P Q) (h : Jet B true Y 1)
    (hb : Jet B false Y 2) (hl : Control B true (delta Y))
    (ha : ∀ {F Φ}, System M F Φ → Jet B true (acting F Y) 1) : Jet B true Y 2 := by
  obtain ⟨C,hC,hb'⟩ := (show ∃ C > (0:ℝ), _ from hb.norm.hess)
  refine Jet.of_norm h.reg fun j hj => ?_
  rcases (show j ≤ 1 ∨ j = 2 by omega) with hj|rfl
  · exact (h.mono hj).norm
  intro ε hε
  suffices hh : ∀ᶠ i in atTop, ∀ x ∈ d.closed, ‖Hess (Y i) (P i x)‖ ≤ ε by
    filter_upwards [hh] with i hi y hy
    have he := (M.coord i).backward _ hy
    have h₀ := hi _ he.2.1
    rw [he.2.2,Hess,← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv] at h₀
    simpa only [magnitude,abs_norm] using h₀
  apply Coast.uniform M.limit.compact
  intro σ hσ X x hx hx' ht
  let A := fun i => Hess (Y (σ i)) (P (σ i) (X i))
  have hk : ∀ᶠ i in atTop, ‖A i‖ ≤ C := by
    filter_upwards [hσ.eventually hb'] with i hi
    exact (le_abs_self ‖A i‖).trans (hi _ ((M.coord _).forward _ (hx i)).2.1)
  exact compact_limit (Z := Tensor N) (A := A) hk (fun {τ} hτ T he =>
    vanish M h hl ha (hσ.comp hτ) (X := X ∘ τ) (fun _ => hx _)
      hx' (ht.comp hτ) T he) hε

lemma recover (M : Motion atTop B d P Q) (h : Jet B true Y (k+1))
    (hb : Jet B false Y (k+2)) (hl : Jet B true (delta Y) k)
    (ha : ∀ {F Φ}, System M F Φ → Jet B true (acting F Y) (k+1)) :
    Jet B true Y (k+2) := by
  induction k generalizing Y with
  | zero => exact recover_two M h hb hl.value ha
  | succ k ih =>
    refine ⟨h.reg,h.value,fun j => ih (h.diff j) (hb.diff j) ?_ ?_⟩
    · exact (hl.diff j).replace M.valid (h.reg.step j).delta (step_delta h.reg j)
    intro F Φ H
    exact h.commute H (ha H) j

end Corner.BoundaryJets
