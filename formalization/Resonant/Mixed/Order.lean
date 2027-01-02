module
public import Resonant.Mixed.Solve
public import Resonant.RankOne.Ranges

@[expose] public noncomputable section
namespace Corner.Mixed
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 300000
open scoped ContDiff
open Away
variable {ι Y Z W V : Type}
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    {R : Regime ι} {τ : ι → Y} {n m k : ℕ} {b : Bool}
    {f g : ι → Y → Z} {P : (ι → Z) → Prop} {Q : (ι → W) → Prop}


namespace Run

lemma differential (h : Path R τ b (n+1) f) :
    Path R τ b n (fun i => fderiv ℝ (f i)) :=
  testOp (h.reg.mono fun _ hi => hi.fderiv_right (by simp)) fun _ hv => h.next hv

lemma of_differential (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f i) (τ i))
    (hv : Cost R b (fun i => f i (τ i))) (h : Path R τ b n (fun i => fderiv ℝ (f i))) :
    Path R τ b (n+1) f :=
  ⟨hs,hv,fun _ hu => (h.applyLeft (Run.fixed hu)).test⟩

lemma iterated (h : Path R τ b n f) (k : ℕ) (hk : k ≤ n) :
    Cost R b (fun i => iteratedFDeriv ℝ k (f i) (τ i)) := by
  induction k generalizing n Z with
  | zero =>
    exact Cost.of_le h.val (Eventually.of_forall fun _ => (norm_iteratedFDeriv_zero ..).le)
  | succ k ih =>
    obtain _|n := n
    · omega
    exact Cost.of_le (ih h.differential (by omega))
      (Eventually.of_forall fun _ => (norm_iteratedFDeriv_fderiv ..).symm.le)

lemma of_iterated (hs : ∀ᶠ i in R.l, ContDiffAt ℝ ∞ (f i) (τ i))
    (hc : ∀ k ≤ n, Cost R b (fun i => iteratedFDeriv ℝ k (f i) (τ i))) :
    Path R τ b n f := by
  have hv : Cost R b (fun i => f i (τ i)) := Cost.of_le (hc 0 (Nat.zero_le _))
    (Eventually.of_forall fun _ => (norm_iteratedFDeriv_zero ..).symm.le)
  induction n generalizing Z with
  | zero => exact ⟨hs,hv⟩
  | succ n ih =>
    refine of_differential hs hv (ih (hs.mono fun _ hi => hi.fderiv_right (by simp)) ?_ ?_)
    · exact fun k hk => Cost.of_le (hc (k+1) (by omega))
        (Eventually.of_forall fun _ => (norm_iteratedFDeriv_fderiv ..).le)
    · exact Cost.of_le (hc 1 (by omega)) (Eventually.of_forall fun _ =>
        by rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_zero])

lemma pull {ν : Type} {S : Regime ν} {σ : ν → ι} (h : Path R τ b n f)
    (ht : Tendsto σ S.l R.l) (he : ∀ i, S.h i = R.h (σ i)) :
    Path S (τ ∘ σ) b n (f ∘ σ) :=
  of_iterated (ht.eventually h.reg) fun k hk => RankOne.pull (h.iterated k hk) ht he

lemma linear (hf : Y →L[ℝ] Z) (hτ : Cost R false τ) :
    Path R τ false n (fun _ => hf) := by
  induction n with
  | zero => exact ⟨Eventually.of_forall fun _ => hf.contDiff.contDiffAt,hτ.clm hf⟩
  | succ n ih =>
    apply ih.build
    intro v hv
    exact (fixed (hv.clm hf)).congr (Eventually.of_forall fun i =>
      Eventually.of_forall fun y => by rw [step,hf.fderiv])

lemma pre [Law R P] {σ : ι → W} (L : W →L[ℝ] Y)
    (h : Run R (fun i => L (σ i)) P n f) :
    Run R σ P n (fun i => f i ∘ L) := by
  induction n generalizing f with
  | zero => exact ⟨h.reg.mono fun _ hi => hi.comp _ L.contDiff.contDiffAt,h.val⟩
  | succ n ih =>
    apply (ih h.down).build
    intro v hv
    apply (ih (h.next (hv.clm L))).congr
    filter_upwards [h.reg] with i hi
    filter_upwards [L.continuous.continuousAt.eventually (nearby hi)] with y hy
    exact DFunLike.congr_fun ((hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv) _

end Run

end Corner.Mixed
