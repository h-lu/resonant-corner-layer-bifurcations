module
public import Resonant.Mobile.Motion

@[expose] public noncomputable section
namespace Corner.Mobile
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 400000
variable {N : ℕ} {d e : Data N} {x y z : E N}
  {D Ω T : Set (E N)} {S : Set (Data N)} {U V : Refs N}
  {v : Normal} {u w f g φ ψ p q : Field N} {i j k n : ℕ} {a b c h r s t L K ε : ℝ}
  {Y : Directions N} {A : Corner.Jets N} {χ χb δ : Line} {Φ Ψ : E N → E N}
variable {ι : Type} {l : Filter ι} {P Q : ι → E N → E N} {X : ι → E N}
  {B : ι → Data N}

lemma select {B : ℕ → Data N} {X : ℕ → E N} (hs : SmoothCompactData S)
    (hb : ∀ i, B i ∈ S) (hx : ∀ i, X i ∈ (B i).closed) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ d ∈ S, ∃ P Q, Motion atTop (B ∘ σ) d P Q ∧
      ∃ W : ℕ → E N, ∃ x ∈ d.closed, (∀ i, W i ∈ d.closed) ∧
        Tendsto W atTop (𝓝 x) ∧ (∀ i, P i (W i) = X (σ i)) := by
  obtain ⟨σ,hσ,d,hd,P,Q,M⟩ := extract hs hb
  let Z i := Q i (X (σ i))
  have hz (i) : Z i ∈ d.closed := ((M.coord i).backward _ (hx (σ i))).2.1
  obtain ⟨x,hx',τ,hτ,ht⟩ := M.limit.compact.tendsto_subseq hz
  exact ⟨σ ∘ τ,hσ.comp hτ,d,hd,P ∘ τ,Q ∘ τ,M.reindex hτ.tendsto_atTop,
    Z ∘ τ,x,hx',fun i => hz (τ i),ht,fun i =>
      ((M.coord (τ i)).backward _ (hx (σ (τ i)))).2.2⟩

lemma bounded (hs : SmoothCompactData S) {F : Data N → Field N}
    (h : ∀ {B : ℕ → Data N} {d P Q} {X : ℕ → E N} {x}, Motion atTop B d P Q →
      (∀ i, B i ∈ S) → d ∈ S → (∀ i, X i ∈ d.closed) → x ∈ d.closed →
      Tendsto X atTop (𝓝 x) → Tendsto (fun i => F (B i) (P i (X i))) atTop (𝓝 (F d x))) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ d.closed, F d x ≤ C := by
  by_contra! hn
  choose B hb X hx hbad using fun i : ℕ => hn (i+1) (by positivity)
  obtain ⟨σ,hσ,d,hd,P,Q,M,W,x,hx',hw,ht,hp⟩ := select hs hb hx
  have hl := h M (fun _ => hb _) hd hw hx' ht
  have hu := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hσ.tendsto_atTop
  obtain ⟨i,hi,hg⟩ := ((hl.eventually (Iio_mem_nhds (lt_add_one _))).and
    (hu.eventually (eventually_ge_atTop (F d x)))).exists
  change F (B (σ i)) (P i (W i)) < F d x + 1 at hi
  rw [hp] at hi
  exact (not_lt_of_ge (add_le_add_left (show F d x ≤ σ i from hg) (1:ℝ))) ((hbad _).trans hi)

lemma size (hs : SmoothCompactData S) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ d.closed, ‖x‖ ≤ C :=
  bounded (F := fun _ x => ‖x‖) hs fun M _ _ hx _ ht =>
    (M.direct (Eventually.of_forall hx) ht 0).value.norm

lemma means (hs : SmoothCompactData S) (j : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j d.p x‖ ≤ C :=
  bounded (F := fun d x => ‖iteratedFDeriv ℝ j d.p x‖) hs fun M _ _ hx hx' ht =>
    ((M.mean (Eventually.of_forall hx) ht hx' j).atOrder j le_rfl).norm

lemma gaps (hs : SmoothCompactData S) (j : ℕ) :
    ∃ C > 0, ∀ d ∈ S, ∀ x ∈ d.closed, ‖iteratedFDeriv ℝ j d.q x‖ ≤ C :=
  bounded (F := fun d x => ‖iteratedFDeriv ℝ j d.q x‖) hs fun M _ _ hx hx' ht =>
    ((M.gap (Eventually.of_forall hx) ht hx' j).atOrder j le_rfl).norm

lemma common_radius (hs : SmoothCompactData S) :
    ∃ r > 0, (∀ d ∈ S, 4*r < d.r₀) ∧ (∀ d ∈ S, ∀ e ∈ S, ∀ D, CommonLowerJets d e D →
      d.tube D (Ioo (-r) r) = e.tube D (Ioo (-r) r)) := by
  obtain ⟨c,hc,h⟩ := hs.2.1
  exact ⟨c/8,by positivity,fun d hd => by linarith [(h _ hd).1],
    fun _ _ _ _ _ he => Locality.common_tube he.2.2.2.1 _⟩


end Corner.Mobile
