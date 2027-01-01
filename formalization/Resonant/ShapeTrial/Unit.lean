module
public import Resonant.ShapeTrial.Real
public import Resonant.WaveGram.Phase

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

variable {R : ℕ → ℕ → Window D → ℂ}

lemma mode_bracket (q : Window D) (f g : Wave) :
    bracket (q.mode f) (q.mode g) = bracket f g := by
  unfold bracket
  congr 1
  funext z x
  simp only [Window.mode,ShapeFrame.spin,Complex.star_def,map_mul]
  rw [show conj (phase (q.n*x)) * conj (f z x) * (phase (q.n*x) * g z x) =
    conj (f z x) * g z x * (conj (phase (q.n*x)) * phase (q.n*x)) by ring,
    Complex.conj_mul',Orbit.phase_norm]
  simp

def pair (A : Terms) (q : Window D) (i j : ℕ) := bracket (A i q.p) (A j q.p)

lemma diagonal (hv : Calibrated v) (H : ShapeFlow.Series v I W A e) (q : Window D) (n : ℕ) :
    (Triangular.eval (n+1) (q.t:ℂ) (Triangular.diagonal (pair A q))).re = 1 := by
  have he (i : ℕ) : (Triangular.diagonal (pair A q) (i+1)).re = 0 := by
    rw [Triangular.diagonal,Complex.re_sum]
    exact H.gram i q.hp
  have h₀ : Triangular.diagonal (pair A q) 0 = 1 := by
    simp [Triangular.diagonal,pair,H.ground,TransportFlow.ground_norm hv]
  rw [Triangular.eval,Finset.sum_range_succ']
  simp [h₀,← Complex.ofReal_pow,he]

lemma high_limited (hU : ∀ i j, Limited (R i j)) (n : ℕ) :
    Limited (fun q : Window D => Triangular.high n (q.t:ℂ) (fun i j => R i j q)) := by
  let b := fun i j (q : Window D) => if n ≤ i+j then (q.t:ℂ)^(i+j-n) • R i j q else 0
  have hb (i j) : Limited (b i j) := by
    by_cases ht : n ≤ i+j
    · unfold b
      simp only [ite_eq_left ht]
      exact (step_limited _).mul (hU i j)
    simpa only [b,ite_eq_right ht] using (Limited.const (ι := Window D) 0)
  exact sum_limited _ (a := fun i q => ∑ j ∈ Finset.range n, b i j q) fun i =>
    sum_limited _ (a := b i) (hb i)

theorem unit (hv : Calibrated v) (ho : IsOpen I) (H : ShapeFlow.Series v I W A e) (n : ℕ) :
    ∃ C > 0, ∀ q : Window D,
      |waveNorm (wave A (n+1) q)^2 - 1| ≤ C*q.t^(n+1) := by
  have hh (i j) : Limited (fun q : Window D => pair A q i j) :=
    limited ((H.amp i).pair (H.amp j) ho) D
  obtain ⟨C,hC,h⟩ := high_limited hh (n+1)
  refine ⟨C,hC,fun q => ?_⟩
  have hr := (amp (D := D) H.amp (n+1)).rapid q
  have hd := Compass.diag hr
  have hs := WaveGram.square (F := fun i => A i q.p) (fun i => (H.amp i).rapid q.hp) (n+1) q.t
  have hp : 0 ≤ (bracket (partialWave A (n+1) q) (partialWave A (n+1) q)).re := by
    rw [hd,← Complex.ofReal_pow,Complex.ofReal_re]
    positivity
  rw [wave,waveNorm,mode_bracket,Real.sq_sqrt hp,partialWave,hs,Complex.add_re,
    show (fun i j => bracket (A i q.p) (A j q.p)) = pair A q by rfl,
    diagonal hv H q n,add_sub_cancel_left]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg q.t_pos.le,mul_comm C]
  exact mul_le_mul_of_nonneg_left (h q) (pow_nonneg q.t_pos.le _)

end Corner.ShapeTrial
