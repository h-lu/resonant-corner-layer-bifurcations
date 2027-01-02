module
public import Resonant.FibreShape.Zone
public import Resonant.ShapeTrial.Cutoff
public import Resonant.ShapeTrial.Rows
public import Resonant.ShapeTrial.Trial
public import Resonant.ShapeTrial.Real
public import Resonant.ShapeTrial.Test
public import Resonant.ShapeTrial.Along

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeTrial.Cutoff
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
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.AxialBlock v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}
open ShapePeel (axial_discrepancy sample)

def axial_gate (B : ShapeStrip.AxialBlock v P) : ShapeOrder.Family :=
  fun q p => switch (B.Y q.1) q.2 p.1 - 1

def axial_gap (B : ShapeStrip.AxialBlock v P) (S : Scale) (i j : Axis) (T : ℕ → Profile) (n : ℕ) :
    ShapeOrder.Family := fun q p =>
  Shear.normalized S (B.Y q.1) i j q.2 p - q.2 * sample T n q p

lemma axial_multiply (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i j : Axis) :
    Order (n+1) (fun q => coef (axial_discrepancy B S i j (Z i j) n) q (X₀ q)) := by
  obtain ⟨m,L,hL,h⟩ := hZ.global_bound D₀.inside D₀.compact hs i j n
  obtain ⟨C,hC,g⟩ := hx.bound (m+2)
  refine ⟨L*C,by positivity,?_⟩
  filter_upwards [toward.eventually h] with q hh z x
  have ht := hh _ q.mem (z,x)
  have hg := g q z x
  rw [pow_add] at hg
  simp only [norm_mul,coef,Complex.norm_real,Real.norm_eq_abs]
  have hk := mul_le_mul_of_nonneg_left ht
    (show 0 ≤ (1+|z|)^2*‖X₀ q z x‖ from mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hp := q.pos
  dsimp only at hk
  linarith only [hk,mul_le_mul_of_nonneg_left hg (show 0 ≤ L*q.h^(n+1) by positivity)]

lemma axial_cutoff (hx : Bundle X₀) (n : ℕ) :
    Order n (fun q => coef (axial_gate B) q (X₀ q)) := by
  obtain ⟨C,hC,h⟩ := hx.exterior 2 n
  refine ⟨C,hC,?_⟩
  filter_upwards [h,toward.eventually Strip.log_pos] with q hh hr z x
  have hm := B.smooth (B.inside (interior_subset (D₀.inside q.mem)))
  obtain ⟨hs,hu,ht⟩ := hm.2.2.2.2.2.2.2.2.2.2.2.1 (z/Rlog q.h)
  simp only [coef,axial_gate,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  rcases le_total |z| (Rlog q.h) with ha|ha
  · rw [switch,ht (by rw [abs_div,abs_of_pos hr,div_le_iff₀ hr,one_mul]; exact ha),
      sub_self,abs_zero,zero_mul,mul_zero]
    exact mul_nonneg hC.le (pow_nonneg q.pos.le n)
  have hb : |switch (B.Y q.ρ) q.h z - 1| ≤ 1 := abs_le.mpr (by unfold switch; constructor <;> linarith)
  exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) hb)
    (sq_nonneg _)).trans (hh z x ha)

lemma axial_entry (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i j : Axis) :
    Order (n+1) (fun q => coef (axial_gap B S i j (Z i j) n) q (X₀ q)) := by
  have h := axial_cutoff (trunc_ok hZ.toTable hx i j n) n
  refine ((axial_multiply hZ hs hx n i j).add h.shift).congr ?_
  intro q
  funext z x
  simp only [coef,axial_gap,axial_discrepancy,axial_gate,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  ring
end Corner.ShapeTrial

-- Fibre-weighted version of Resonant.ShapeTrial.Rows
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
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.AxialBlock v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

def axial_term (B : ShapeStrip.AxialBlock v P) (S : Scale) (Z : Entries) (n : ℕ)
    (q : Window D) (f : Wave) (i j : Axis) :=
  coef (axial_gap B S i j (Z i j) (n+1)) q (front j q.p f) +
    (q.h:ℂ) • coef (axial_gap B S i j (Z i j) n) q (back j q.p f)

theorem axial_identity (hf : rapidWave f) (B : ShapeStrip.AxialBlock v P) (S : Scale) (Z : Entries)
    (n : ℕ) (q : Window D) (i : Axis) :
    Flux.rowWave S (B.Y q.ρ) q.h (q.mode f) i - (q.h:ℂ) • rows Z (n+1) q f i =
      q.mode (∑ j, axial_term B S Z n q f i j) := by
  funext z x
  simp only [Pi.sub_apply,Flux.rowWave,q.part hf]
  simp only [rows,distribute,Window.mode,ShapeFrame.spin,Pi.smul_apply,smul_eq_mul,
    Finset.sum_apply,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [axial_term,coef,axial_gap,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring

lemma axial_term_order (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i j : Axis) :
    Order (n+2) (fun q => axial_term B S Z n q (X₀ q) i j) :=
  (axial_entry hZ hs (hx.act (hZ.front_ok j).op) (n+1) i j).add
    (axial_entry hZ hs (hx.act (hZ.back_ok j).op) n i j).shift

lemma axial_row_order (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) (i : Axis) :
    Order (n+2) (fun q => Flux.rowWave S (B.Y q.ρ) q.h (q.mode (X₀ q)) i -
      (q.h:ℂ) • rows Z (n+1) q (X₀ q) i) := by
  have he := Order.sum (Y := fun q j => axial_term B S Z n q (X₀ q) i j)
    (axial_term_order hZ hs hx n i)
  exact he.mode.congr fun q => axial_identity (hx.rapid q) B S Z n q i
end Corner.ShapeTrial

-- Fibre-weighted version of Resonant.ShapeTrial.Trial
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
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.AxialBlock v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

theorem axial_row_bounds (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (hx : Bundle X₀) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D₀, ∀ i,
      Flux.Major (Flux.rowWave S (B.Y q.ρ) q.h (q.mode (X₀ q)) i -
        (q.h:ℂ) • rows Z (n+1) q (X₀ q) i) (C*q.h^(n+1)) := by
  have h := fun i => (axial_row_order hZ hs hx n i).relax
  unfold Order at h
  choose C hp he using h
  refine ⟨∑ i, C i,Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty,?_⟩
  filter_upwards [eventually_all.mpr he] with q hh i
  exact Flux.major_of_le (hh i) (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun j _ => (hp j).le) (Finset.mem_univ i)) (pow_nonneg q.pos.le _))

theorem axial_complex_trial (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (H : ShapeFlow.Series v (interior B.K) (powers Z) A e) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D₀,
      FluxSeries.ComplexTrial v (B.Y q.ρ) S q.h (q.center v) (C*q.t^(n+2))
        (correction e (n+1) q) (wave A (n+2) q) (flow Z A (n+2) q) := by
  have hA := amp (D := D₀) H.amp (n+2)
  obtain ⟨L,hL,hb⟩ := bulk (D := D₀) B.cal hZ.toTable H n
  obtain ⟨C,hC,hr⟩ := axial_row_bounds hZ hs hA (n+1)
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

-- Fibre-weighted version of Resonant.ShapeTrial.Real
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
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.AxialBlock v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

theorem axial_trial (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (H : ShapeFlow.Series v (interior B.K) (powers Z) A e) (n : ℕ) :
    ∃ C > 0, ∀ᶠ q in limit D₀, 1/2 ≤ waveNorm (wave A (n+2) q)^2 →
      ∃ a G, |a-q.center v| ≤ C*q.h^2 ∧
        Flux.Trial v (B.Y q.ρ) S q.h 1 a (C*q.t^(n+2)) (wave A (n+2) q) G := by
  obtain ⟨L,hL,h⟩ := axial_complex_trial (D₀ := D₀) hZ hs H n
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

-- Fibre-weighted version of Resonant.ShapeTrial.Test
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
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.AxialBlock v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}

structure AxialQuality (B : ShapeStrip.AxialBlock v P) (S : Scale) (ρ h : ℝ)
    (n : ℕ) (f : Wave) (c C ε : ℝ) : Prop where
  test : Corner.Orientation.Test (ShapeFrame.seed v n) f (c*ε)
  trial : ∃ a G, |a-(-v.a + momentum ρ h n ^ 2)| ≤ C*h^2 ∧
    Flux.Trial v (B.Y ρ) S h 1 a (C*ε) f G

theorem axial_sequence (hZ : ShapePeel.AxialExpansion B Z) (hs : S.L.potential = v.lower)
    (H : ShapeFlow.Series v (interior B.K) (powers Z) A e) (n : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ q in limit D₀, c*q.t ≤ 1/8 →
      AxialQuality B S q.ρ q.h q.n (wave A (n+2) q) c C (q.t^(n+2)) := by
  obtain ⟨c,hc,he⟩ := test (D := D₀) B.cal isOpen_interior H n
  obtain ⟨C,hC,ht⟩ := axial_trial (D₀ := D₀) hZ hs H n
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [ht] with q hq hh
  exact ⟨(he q hh).1,hq (he q hh).2⟩
end Corner.ShapeTrial

-- Fibre-weighted version of Resonant.ShapeTrial.Along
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
  {F G U V : Profile} {m₀ : ℤ} {B : ShapeStrip.AxialBlock v P}
  {A : Terms} {e : Energy} {Z : Entries} {W : Powers}
  {L : ShapeAmp.Action} {i₀ j₀ : Axis} {α β : ℂ} {f g w u : Wave}
variable {D : Slab I} {q : Window D} {X Y : Window D → Wave} {d r₀ : Window D → ℂ}
variable {D₀ : Slab (interior B.K)} {X₀ : Window D₀ → Wave}
open ShapeZone (Zone)
open ShapeCount (AxialReady)
variable {ι : Type} {R : Away.Regime ι} {d₁ : ι → ℝ} {N M₀ : ι → ℕ} {γ D₁ : ℝ}

def axial_slab (H : AxialReady B K S γ D₁ ε) : Slab (interior B.K) :=
  ⟨K,ShapeZone.ceiling v γ,H.compact,H.inside,
    fun _ hr => ShapeAngle.pos B.family (B.inside (interior_subset (H.inside hr)))⟩

lemma axial_windows (H : AxialReady B K S γ D₁ ε) (J : Zone v K γ d₁ R N M₀) :
    ∀ᶠ i in R.l, ∃ q : Window (axial_slab H), q.ρ = d₁ i ∧ q.h = R.h i ∧ q.n = N i := by
  filter_upwards [J.shape,R.down.eventually (Ioc_mem_nhdsGT one_pos),
    J.nonzero,(J.axial_step_zero H).eventually (ge_mem_nhds one_pos),J.k_le] with i hr hh hn ht hk
  exact ⟨⟨_,_,_,hr,hh.1,hh.2,hn,ht,hk⟩,rfl,rfl,rfl⟩

theorem axial_along (H : AxialReady B K S γ D₁ ε) (J : Zone v K γ d₁ R N M₀)
    (hZ : ShapePeel.AxialExpansion B Z) (ha : ShapeFlow.Series v (interior B.K) (powers Z) A e)
    (n : ℕ) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ i in R.l, AxialQuality B S (d₁ i) (R.h i) (N i)
      (approx A (n+2) (d₁ i) (R.h i) (N i)) c C (step (d₁ i) (N i)^(n+2)) := by
  obtain ⟨c,hc,C,hC,he⟩ := axial_sequence (D₀ := axial_slab H) hZ H.ground.potential ha n
  rw [limit,eventually_comap] at he
  have hu : Tendsto (fun i => c*step (d₁ i) (N i)) R.l (𝓝 0) := by
    simpa using (J.axial_step_zero H).const_mul c
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [axial_windows H J,R.down.eventually he,
    hu.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8))] with i hq hh ht
  obtain ⟨q,hρ,hh',hn⟩ := hq
  rw [← hρ,← hn] at ht
  rw [← hρ,← hh',← hn]
  exact hh q hh' ht
end Corner.ShapeTrial
