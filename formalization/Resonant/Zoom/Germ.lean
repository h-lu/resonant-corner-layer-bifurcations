module
public import Resonant.Zoom.Pass

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u V : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A B P Q : ι → Field N}

variable {U : Ultrafilter ι}
variable {X Y Z T : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    [NormedAddCommGroup T] [NormedSpace ℝ T]
variable {a : ι → X} {b : X} {m : ι → X → Y} {m₀ : X → Y}
    {k : ι → X → Z} {k₀ : X → Z}



def Tracks (l : Filter ι) (a : ι → X) (b : X) :
    ℕ → {Y : Type} → [NormedAddCommGroup Y] → [NormedSpace ℝ Y] →
    (ι → X → Y) → (X → Y) → Prop
  | 0, _, _, _, m, m₀ => Tendsto (fun i => m i (a i)) l (𝓝 (m₀ b))
  | n+1, _, _, _, m, m₀ => Tendsto (fun i => m i (a i)) l (𝓝 (m₀ b)) ∧
      Tracks l a b n (fun i => fderiv ℝ (m i)) (fderiv ℝ m₀)

structure Germ (l : Filter ι) (a : ι → X) (b : X) (n : ℕ) (m : ι → X → Y) (m₀ : X → Y) : Prop where
  reg : ∀ᶠ i in l, ContDiffAt ℝ ∞ (m i) (a i)
  smooth : ContDiffAt ℝ ∞ m₀ b
  jets : Tracks l a b n m m₀

lemma Germ.val (h : Germ l a b n m m₀) : Tendsto (fun i => m i (a i)) l (𝓝 (m₀ b)) := by
  cases n with
  | zero => exact h.jets
  | succ => exact h.jets.1

lemma Germ.der (h : Germ l a b (n+1) m m₀) :
    Germ l a b n (fun i => fderiv ℝ (m i)) (fderiv ℝ m₀) :=
  ⟨h.reg.mono fun _ hi => hi.fderiv_right (by simp),h.smooth.fderiv_right (by simp),h.jets.2⟩

lemma Germ.down (h : Germ l a b (n+1) m m₀) : Germ l a b n m m₀ := by
  induction n generalizing Y with
  | zero => exact ⟨h.reg,h.smooth,h.val⟩
  | succ _ ih => exact ⟨h.reg,h.smooth,h.val,(ih h.der).jets⟩

lemma Germ.congr {g : ι → X → Y} {g₀ : X → Y} (h : Germ l a b n m m₀)
    (he : ∀ᶠ i in l, m i =ᶠ[𝓝 (a i)] g i) (he₀ : m₀ =ᶠ[𝓝 b] g₀) :
    Germ l a b n g g₀ := by
  refine ⟨(h.reg.and he).mono fun i hi => hi.1.congr_of_eventuallyEq hi.2.symm,
    h.smooth.congr_of_eventuallyEq he₀.symm,?_⟩
  induction n generalizing Y with
  | zero =>
    rw [Tracks,← he₀.eq_of_nhds]
    exact h.val.congr' (he.mono fun i hi => hi.eq_of_nhds)
  | succ _ ih =>
    rw [Tracks,← he₀.eq_of_nhds]
    exact ⟨h.val.congr' (he.mono fun i hi => hi.eq_of_nhds),
      ih h.der (he.mono fun _ e => e.fderiv) he₀.fderiv⟩

lemma Germ.fixed (ht : Tendsto a l (𝓝 b)) (hm : ∀ᶠ i in l, ContDiffAt ℝ ∞ m₀ (a i))
    (hb : ContDiffAt ℝ ∞ m₀ b) : Germ l a b n (fun _ => m₀) m₀ := by
  induction n generalizing Y with
  | zero => exact ⟨hm,hb,hb.continuousAt.tendsto.comp ht⟩
  | succ _ ih => exact ⟨hm,hb,hb.continuousAt.tendsto.comp ht,
      (ih (hm.mono fun _ hi => hi.fderiv_right (by simp)) (hb.fderiv_right (by simp))).jets⟩

lemma Germ.const {c : ι → Y} {d : Y} (hc : Tendsto c l (𝓝 d)) :
    Germ l a b n (fun i _ => c i) (fun _ => d) := by
  induction n generalizing Y with
  | zero => exact ⟨Eventually.of_forall fun _ => contDiffAt_const,contDiffAt_const,hc⟩
  | succ _ ih =>
    refine ⟨Eventually.of_forall fun _ => contDiffAt_const,contDiffAt_const,hc,?_⟩
    exact ((ih (c := fun _ => (0:X →L[ℝ] Y)) tendsto_const_nhds).congr
      (Eventually.of_forall fun i => Eventually.of_forall fun x => by simp)
      (Eventually.of_forall fun x => by simp)).jets

end Corner.Zoom

