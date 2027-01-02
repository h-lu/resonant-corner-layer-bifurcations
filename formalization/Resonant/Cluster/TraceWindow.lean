module
public import Resonant.Cluster.IntervalReady
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}
variable {P₀ : ι → ℝ → System B k} {ζ : ι → ComplexAmp k} {ξ₀ : ι → E k} {σ : ι → ℝ}
variable {L₀ P Q₀ : ℝ} {e₀ : ι → ℝ → Fin k → Field N} {Z₀ : ι → ℝ → ComplexAmp k → E N → ℂ}
    {Y₀ : ι → ChartData B k}

def assemble (P : ι → ℝ → System B k) (σ : ι → ℝ)
    (e : ι → ℝ → Fin k → Field N) (Z : ι → ℝ → ComplexAmp k → E N → ℂ) (i : ι) :
    ChartData B k := ⟨P i,σ i,e i,Z i⟩

lemma trace_window (hr : Interval B U ε) (hPQ : P < Q₀)
    (h : ∀ᶠ i in (boxes R P).l, Ready β U c ε (tick mode (R.h i.1)) (P₀ i.1)
      (R.h i.1 ^ d) (δ i.1) (R.h i.1 ^ L) i.2) :
    ∃ (e : ι → ℝ → Fin k → Field N) (Z : ι → ℝ → ComplexAmp k → E N → ℂ),
      ∀ᶠ i in (boxes R Q₀).l, ∀ᶠ t in 𝓝 i.2,
        TraceAt β (δ i.1) (assemble P₀ (radius R d) e Z i.1) t (3 * R.h i.1 ^ L) := by
  let G := fun i => ∀ t, |t| ≤ R.h i ^ P → Ready β U c ε (tick mode (R.h i)) (P₀ i)
    (R.h i ^ d) (δ i) (R.h i ^ L) t
  have he : ∀ i, ∃ (e : ℝ → Fin k → Field N) (Z : ℝ → ComplexAmp k → E N → ℂ),
      0 < R.h i ∧ G i → ∀ t, |t| < R.h i ^ P / 2 → ∀ᶠ u in 𝓝 t,
        TraceAt β (δ i) (⟨P₀ i,R.h i ^ d,e,Z⟩ : ChartData B k) u (3 * R.h i ^ L) := by
    intro i
    by_cases hi : 0 < R.h i ∧ G i
    · obtain ⟨e,Z,hZ⟩ := interval_trace hr (tick_smooth mode _)
        (Real.rpow_pos_of_pos hi.1 L) hi.2
      exact ⟨e,Z,fun _ => hZ⟩
    exact ⟨0,0,fun h => (hi h).elim⟩
  choose e Z hz using he
  refine ⟨e,Z,boxes_iff.mpr ?_⟩
  filter_upwards [R.pos,boxes_iff.mp h,RankOne.shrink_bound R hPQ 2 zero_lt_one] with i hp ht hs t hy
  apply hz i ⟨hp,ht⟩ t
  linarith

lemma smaller_window (R : Regime ι) (hpq : P < Q₀) :
    Tendsto id (boxes R Q₀).l (boxes R P).l := by
  intro S hS
  change ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ P → (i,t) ∈ S at hS
  change ∀ᶠ i in R.l, ∀ t, |t| ≤ R.h i ^ Q₀ → (i,t) ∈ S
  filter_upwards [hS,R.scale] with i hi hs t ht
  exact hi t (ht.trans (Real.rpow_le_rpow_of_exponent_ge hs.1 hs.2 hpq.le))

structure Traced (β : Weight B) (R : Regime ι) (τ : ι → ℝ) (δ : ι → ℝ)
    (P₀ : ι → ℝ → System B k) (d L : ℝ) (A : ι → ChartData B k) : Prop where
  sys : ∀ i, (A i).sys = P₀ i
  scale : ∀ i, (A i).scale = R.h i ^ d
  near : ∀ᶠ i in R.l, ∀ᶠ t in 𝓝 (τ i), TraceAt β (δ i) (A i) t (3 * R.h i ^ L)

lemma Traced.pull {κ : Type} {R' : Regime κ} {π : κ → ι}
    (h : Traced β R τ δ P₀ d L Y₀) (ht : Tendsto π R'.l R.l) (he : ∀ i, R'.h i = R.h (π i)) :
    Traced β R' (τ ∘ π) (δ ∘ π) (P₀ ∘ π) d L (Y₀ ∘ π) := by
  refine ⟨fun _ => h.sys _,fun _ => by rw [Function.comp_apply,h.scale,he],?_⟩
  exact (ht.eventually h.near).mono fun i hi => by rw [he]; exact hi


end Corner.Cluster
