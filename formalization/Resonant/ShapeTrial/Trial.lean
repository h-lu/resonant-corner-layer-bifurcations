module
public import Resonant.ShapeTrial.Rows
public import Resonant.FluxSeries.Bulk

@[expose] public noncomputable section
namespace Corner.ShapeTrial
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeAmp ShapeFlow ShapePencil
open ShapeODE (Profile Sector Growing)
open Ripple (Limited radial radial_ground)
open ShapeZone (step momentum)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ k : ℝ} {l m n j i : ℕ} {p : Plane}
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.Block v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

theorem row_bounds (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D₀, ∀ i,
      Flux.Major (Flux.rowWave S (B.Y q.ρ) q.h (q.mode (X₀ q)) i -
        (q.h:ℂ) • rows Z (n+1) q (X₀ q) i) (C*q.h^(n+1)) := by
  have h := fun i => (row_order hZ hs hx n i).relax
  unfold Order at h
  choose C hp he using h
  refine ⟨∑ i, C i,Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr he] with q hh i
  exact Flux.major_of_le (hh i) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => (hp j).le) (Finset.mem_univ i)) (pow_nonneg q.pos.le _))

lemma Order.convert (hc : 0 < C) (q : Window D) (n : ℕ) :
    C*q.h^n ≤ C * |D.cap|^n * q.t^n := by
  rw [mul_assoc,← mul_pow,← q.time_eq,mul_comm q.t]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg q.k_pos.le q.t_pos.le)
      (mul_le_mul_of_nonneg_right (q.bound.trans (le_abs_self _)) q.t_pos.le) n) hc.le

theorem complex_trial (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (H : ShapeFlow.Series v (interior B.K) (powers Z) A e) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D₀,
      FluxSeries.ComplexTrial v (B.Y q.ρ) S q.h (q.center v) (C*q.t^(n+2))
        (correction e (n+1) q) (wave A (n+2) q) (flow Z A (n+2) q) := by
  have hA := amp (D := D₀) H.amp (n+2)
  obtain ⟨L,hL,hb⟩ := bulk (D := D₀) B.cal hZ.toTable H n
  obtain ⟨C,hC,hr⟩ := row_bounds hZ hs hA (n+1)
  refine ⟨L+C*|D₀.cap|^(n+2),by positivity,?_⟩
  filter_upwards [hr] with q h₁
  have ht := pow_nonneg q.t_pos.le (n+2)
  refine ⟨q.mode_rapid (hA.rapid q),fun i =>
    q.mode_rapid ((flux_ok hZ.toTable hA i (n+2)).rapid q),?_,?_⟩
  · exact Flux.major_of_le (hb q (B.Y q.ρ) rfl)
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) ht)
  intro i
  exact Flux.major_of_le (h₁ i) ((Order.convert hC q _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hL.le) ht))

end Corner.ShapeTrial
