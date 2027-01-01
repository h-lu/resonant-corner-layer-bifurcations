module
public import Resonant.ShapeTrial.Trial
public import Resonant.RealShift.Trial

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

lemma Bundle.value (hx : Bundle X) : ∃ C > 0, ∀ q : Window D, Flux.Major (q.mode (X q)) C := by
  obtain ⟨C,hC,h⟩ := hx.bound 2
  exact ⟨C,hC,fun q z x => by rw [q.mode_norm]; exact h q z x⟩

lemma component (hZ : Table I Z) (hx : Bundle X) (i : Axis) :
    ∃ C > 0, ∀ q : Window D, Flux.Major (Flux.part q.h (q.mode (X q)) i) C := by
  have he := (hx.act (hZ.front_ok i).op).add (.scale time_bound (hx.act (hZ.back_ok i).op))
  obtain ⟨C,hC,h⟩ := he.value
  exact ⟨C,hC,fun q => by rw [q.part (hx.rapid q)]; exact h q⟩

lemma sized (hZ : Table I Z) (hx : Bundle X) :
    ∃ C > 0, ∀ q : Window D, RealShift.Sized (q.mode (X q)) q.h C := by
  obtain ⟨A,hA,ha⟩ := hx.value
  choose B hp h using component hZ hx
  have hh := Finset.sum_pos (fun i _ => hp i) (Finset.univ_nonempty (α := Axis))
  refine ⟨A+∑ i, B i,by positivity,fun q =>
    ⟨Flux.major_of_le (ha q) (le_add_of_nonneg_right hh.le),fun i => Flux.major_of_le (h i q) ?_⟩⟩
  exact (Finset.single_le_sum (f := B) (fun j _ => (hp j).le) (Finset.mem_univ i)).trans
    (le_add_of_nonneg_left hA.le)

theorem trial (hZ : ShapePeel.Expansion B Z) (hs : S.L.potential = v.lower)
    (H : ShapeFlow.Series v (interior B.K) (powers Z) A e) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D₀, 1/2 ≤ waveNorm (wave A (n+2) q)^2 →
      ∃ a G, |a-q.center v| ≤ C*q.h^2 ∧
        Flux.Trial v (B.Y q.ρ) S q.h 1 a (C*q.t^(n+2)) (wave A (n+2) q) G := by
  obtain ⟨L,hL,h⟩ := complex_trial (D₀ := D₀) hZ hs H n
  obtain ⟨K,hK,hk⟩ := sized hZ.toTable (amp (D := D₀) H.amp (n+2))
  obtain ⟨C,hC,hd⟩ := energy (D := D₀) H (n+1)
  have hp := RealShift.factor_pos hK.le
  refine ⟨C+RealShift.factor K*L,by positivity,?_⟩
  filter_upwards [h,toward.eventually B.regular] with q hh hv hn
  have hr := (hv q.ρ (interior_subset (D₀.inside q.mem))).toValid
  have hT := RealShift.real_trial B.cal hs hr hh (hk q) hn
  refine ⟨_,_,?_,RealShift.enlarge hT ?_⟩
  · rw [add_sub_cancel_left]
    exact ((Complex.abs_re_le_norm _).trans (hd q)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC.le) (pow_nonneg q.t_pos.le _)

end Corner.ShapeTrial
