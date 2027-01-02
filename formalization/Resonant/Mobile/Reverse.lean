module
public import Resonant.Mobile.Patch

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

lemma id_inv (N : ℕ) : (ContinuousLinearMap.id ℝ (E N)).IsInvertible :=
  ⟨ContinuousLinearEquiv.refl ℝ _,rfl⟩

lemma Tracks.reverse (hp : ∀ᶠ i in l, Patch d (B i) (P i) (Q i))
    (he : ∀ᶠ i in l, Geometry (B i)) (hx : ∀ᶠ i in l, X i ∈ d.closed)
    (ht : Tendsto X l (𝓝 x)) (h : Tracks l X x n P id) :
    Tracks l (fun i => P i (X i)) x n Q id := by
  have hf := (hp.and hx).mono fun i hi => hi.1.forward _ hi.2
  have hg : ∀ᶠ i in l, ContDiffAt ℝ ∞ (Q i) (P i (X i)) :=
    (hp.and hf).mono fun _ hi => (hi.1.backward _ hi.2.2.1).1
  induction n with
  | zero =>
    refine ⟨contDiffAt_id,hg,?_⟩
    rintro (_|j) hj
    · have hu : Tendsto (fun i => Q i (P i (X i))) l (𝓝 x) :=
        ht.congr' (hf.mono fun _ hi => hi.2.2.symm)
      exact (continuousMultilinearCurryFin0 ℝ (E N) (E N)).symm.continuous.continuousAt.tendsto.comp hu
    omega
  | succ n ih =>
    have hq := ih (h.down (Nat.le_succ _))
    refine hq.succ ?_
    let Z := fun i => Q i (P i (X i))
    have hz : Z =ᶠ[l] X := hf.mono fun _ hi => hi.2.2
    have h₁ : Tracks l Z x n (fun i => fderiv ℝ (P i)) (fderiv ℝ id) := by
      refine ⟨h.diff.here,?_,fun j hj => (h.diff.atOrder j hj).congr' ?_⟩
      · filter_upwards [hz,h.diff.there] with i hi hi'
        rwa [hi]
      filter_upwards [hz] with i hi
      rw [hi]
    have h₂ := h₁.comp hq
    have hi : (fderiv ℝ (id : E N → E N) (id x)).IsInvertible := by
      rw [fderiv_id]; exact id_inv _
    have h₃ := h₂.value.eventually hi.eventually_nhds
    have h₄ := (Tracks.fixed (hi.contDiffAt_map_inverse (n := ∞)) h₂.value n
      (h₃.mono fun _ hi => hi.contDiffAt_map_inverse)).comp h₂
    refine ⟨(contDiffAt_id (n := ∞)).fderiv_right (by simp),
      hg.mono fun _ hi => hi.fderiv_right (by simp),fun j hj => ?_⟩
    have h₅ := h₄.atOrder j hj
    have h₆ : ContinuousLinearMap.inverse ∘ (fderiv ℝ (id : E N → E N)) =
        fderiv ℝ (id : E N → E N) := by funext z; simp
    rw [h₆] at h₅
    refine h₅.congr' ?_
    filter_upwards [hp,he,hf,h₃] with i hi he' hf' hi'
    exact (hi.inverse_jet he' hf'.2.1 hi' j).symm

lemma Tracks.push {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {G : ι → E N → Y} {g : E N → Y} (hp : ∀ᶠ i in l, Patch d (B i) (P i) (Q i))
    (he : ∀ᶠ i in l, Geometry (B i)) (hx : ∀ᶠ i in l, X i ∈ d.closed)
    (ht : Tendsto X l (𝓝 x)) (h : Tracks l X x n P id)
    (hg : Tracks l X x n (fun i => G i ∘ P i) g)
    (hs : ∀ᶠ i in l, ContDiffAt ℝ ∞ (G i) (P i (X i))) :
    Tracks l (fun i => P i (X i)) x n G g := by
  have hf := (hp.and hx).mono fun i hi => hi.1.forward _ hi.2
  let Z := fun i => Q i (P i (X i))
  have hz : Z =ᶠ[l] X := hf.mono fun _ hi => hi.2.2
  have h₁ : Tracks l Z x n (fun i => G i ∘ P i) g := by
    refine ⟨hg.here,?_,fun j hj => (hg.atOrder j hj).congr' ?_⟩
    · filter_upwards [hz,hg.there] with i hi hi'
      rwa [hi]
    filter_upwards [hz] with i hi
    rw [hi]
  have h₂ := h₁.comp (h.reverse hp he hx ht)
  refine ⟨hg.here,hs,fun j hj => (h₂.atOrder j hj).congr' ?_⟩
  filter_upwards [hp,he,hf,hs] with i hi he' hf' hs'
  exact (hi.pull_jet he' hf'.2.1 hs' j).symm


end Corner.Mobile
