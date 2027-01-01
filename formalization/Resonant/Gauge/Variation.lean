module
public import Resonant.Gauge.Frame
public import Resonant.PulseTrace.Variation

@[expose] public noncomputable section
namespace Corner.Gauge
open Set Filter Topology Metric MeasureTheory TopologicalSpace TauCeti
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Outside RefBuild Mobile Shore Sample NormalODE
variable {ι κ X Y Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  {x : X} {f : X → Y} {g : Y → Z} {a : ι → X} {F : ι → X → Y}
  {G : ι → Y → Z} {H : ι → X → Z} {w : ι → ℝ} {i j k n : ℕ} {C D : ℝ}
variable {N : ℕ} {d : Data N} {x y : E N} {f₀ : ℝ → Field N}
  {P : Pool N} {v : Normal} {R : Whorl.Branches P v}
  {d₀ : ι → Data N} {u : ι → E N} {B : ι → Field N}
  {b : ι → Spot P} {c : Sample.Path N} {D : Set (E N)}


open FirstTrace
variable {A : ι → ℝ → Field N}

lemma restrict (h : Weighted w (fun i => ((0:ℝ),u i)) (fun i => Function.uncurry (A i))) :
    Weighted w u (fun i => A i 0) := by
  refine ⟨h.pos,fun i => section_smooth (h.smooth i),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound k
  exact ⟨C,hC,fun i => (restrict_norm (F₁ := A i) (h.smooth i) k).trans (hc i)⟩

lemma speed_bound (h : Weighted w (fun i => ((0:ℝ),u i)) (fun i => Function.uncurry (A i))) :
    Weighted w u (fun i => speed (A i)) := by
  refine ⟨h.pos,fun i => speed_smooth ((h.smooth i).of_le (by simp)),fun k => ?_⟩
  obtain ⟨C,hC,hc⟩ := h.bound (k+1)
  refine ⟨C,hC,fun i => ?_⟩
  have ht := speed_norm (F₁ := A i) (h.smooth i) k
  rw [exchange (h.smooth i) k] at ht
  exact ht.trans (hc i)

lemma surface_normals (hP : ∀ i, d₀ i ∈ P.S) (hu : ∀ i, u i ∈ (d₀ i).surface) :
    Tame u (fun i => (d₀ i).normal) := by
  refine ⟨fun i => Zoom.normal_inf (P.compact.1 _ (hP i)) (hu i),fun k => ?_⟩
  obtain ⟨C,hC,h⟩ := Shore.normal_bounds P.compact k
  exact ⟨C,hC,fun i => h _ (hP i) _ (hu i)⟩

lemma pair_cov (hP : ∀ i, d₀ i ∈ P.S) (hu : ∀ i, u i ∈ (d₀ i).surface)
    (h : Weighted w (fun i => ((0:ℝ),u i)) (fun i => Function.uncurry (A i))) (j : ℕ) :
    ∃ C > 0, ∀ i, covNorm (d₀ i) (A i 0) j (u i) ≤ C*w i ∧
      covNorm (d₀ i) (speed (A i)) j (u i) ≤ C*w i := by
  have hn := surface_normals (P := P) hP hu
  obtain ⟨C,hC,hc⟩ := cov_weight hn (restrict h) j
  obtain ⟨D,hD,hd⟩ := cov_weight hn (speed_bound h) j
  exact ⟨max C D,by positivity,fun i =>
    ⟨(hc i).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (h.pos i).le),
      (hd i).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (h.pos i).le)⟩⟩

lemma closed_variation (hd : Geometry d)
    (h : ∀ t, ∀ x ∈ d.closed, ContDiffAt ℝ ∞ (Function.uncurry f₀) (t,x)) :
    FieldVariation d d.closed f₀ (speed f₀) := by
  refine ⟨fun _ hx => speed_smooth ((h 0 _ hx).of_le (by simp)),
    one hd.compact (fun _ hx => (h 0 _ hx).of_le (by simp)),
    .of_forall (fun t _ hx => section_smooth (h t _ hx)),?_,?_⟩
  · intro k
    apply Directional.of_remainder
    intro ε hε
    have hu := one (f := jet f₀ k) hd.compact (fun _ hx => (smooth k (h 0 _ hx)).of_le (by simp))
    filter_upwards [hu.2 ε hε] with t ht y hy
    have he := ht y hy
    rw [exchange (h 0 _ hy)] at he
    exact he
  intro he k
  rw [he]
  exact (PulseTrace.Joint.variation (d := d) (A₁ := f₀)
    (fun t _ hy => h t _ hy.1) hd).2.2.2.2 rfl k


end Corner.Gauge
