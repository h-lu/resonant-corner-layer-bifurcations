module
public import Resonant.Slow.Frozen

@[expose] public noncomputable section
namespace Corner.Slow
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 400000
open Physical Outside NormalODE RefBuild
variable {N : ℕ} {d : Data N} {D K O S : Set (E N)} {v : Normal} {U V : Family N}
  {x y z : E N} {ψ f g : Field N} {χ η w : Line} {a b c r s t h C ε : ℝ}
  {H l : ℕ → ℝ} {Ψ : ℕ → Field N} {L γ ρ d₀ J₂ : ℝ}
  {p : Pulses N} {T : Collar d} {i k n j : ℕ} {m : ℤ}
  {W Y : Coeff N} {F G Z₀ : E N → Line} {M : Annulus.Frame d D ρ}
variable {B Z₁ : Coeff N}
open PulsePrep Folds Reduce
variable {A₀ W₀ : Past N} {Y₀ : Set (Field N)} {p₀ : ℝ}
  {Ξ : ℕ → Controls → ScalarChart N} {Z₀' : ℝ → Field N} {u : Field N}

theorem mean_limit (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (s : Patch d D T K) (hne : D.Nonempty)
    (hy : SeriesBound T K Y) (he : ∀ y ∈ D, Y 0 y = push (Zoom.root d y) w)
    (hw : PulsePrep.Mean v w J₂) (n : ℕ) (hε : 0 < ε) :
    ∀ᶠ i in atTop, SquareBound
      (fun r => meanSq d (innerSum T.ρ Y n (p.H i)) ((Ξ i r).ψ 0) - J₂) ε := by
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨C,hC,hb⟩ := hy.uniform s n
  have ht := hy.average s hv hu hne he hw hs n
  have h₁ : Tendsto (fun i => 3*C*p.H i) atTop (𝓝 0) := by
    simpa using hs.down.2.2.const_mul (3*C)
  filter_upwards [mean_transfer q s.geo hf hC 1 one_pos,
    Metric.tendsto_nhds.mp ht _ (half_pos hε),h₁.eventually (gt_mem_nhds (half_pos hε)),
    (FiniteMean.center_limit hs.down).eventually small] with i hi hz hu' hh
  have ha : SupLE d (innerSum T.ρ Y n (p.H i)) C := by
    intro x _
    simpa using hb _ ⟨hh.1,hh.2.le⟩ x trivial
  rw [Real.dist_eq] at hz
  refine recenter (hi _ (hy.smooth s n _).continuous.continuousOn ha) hz.le ?_
  rw [Real.rpow_one]
  exact (add_le_add (le_of_lt hu') le_rfl).trans_eq (add_halves ε)

theorem trial_pair (q : PulsePrep.Stage v d D U V γ ρ Y₀ p a d₀ J₂ A₀ W₀)
    (hv : Calibrated v) (hu : Reference v d D U) (hL : 0 < p.L) (hγ : 0 < γ)
    (hf : Freeze v p d D U A₀ γ p₀ Ξ) (s : Patch d D T K)
    (hw : RefBuild.Tube v d D T W) {V₀ : Family N} (hp : Preliminary d T W V₀)
    (hy : SeriesBound T K Y) (n : ℕ) :
    ∃ C > 0, ∀ᶠ i in atTop, SquareBound
      (fun r => Pairing d ((Ξ i r).ψ 0) (innerSum T.ρ Y n (p.H i))) (C * (p.H i)^(n+1)) := by
  obtain ⟨_,hs⟩ := q.start hL hγ
  obtain ⟨C,hC,hb⟩ := hy.uniform s n
  obtain ⟨a,ha,he⟩ := paired hv s hu hw hp hy hs n
  let R := C * Real.sqrt (volume.real d.Ω)
  have hr : 0 ≤ R := by unfold R; positivity
  refine ⟨R+a,by positivity,?_⟩
  filter_upwards [varies s.geo hs.down hf (↑(n+1) : ℝ) (by positivity),
    he,(FiniteMean.center_limit hs.down).eventually small] with i hi hz hh r hr'
  let F := innerSum T.ρ Y n (p.H i)
  have hc := (hy.smooth s n (p.H i)).continuous.continuousOn (s := d.closed)
  have hm : norm₂ d F ≤ R := volume_bound s.geo hC.le (fun x _ => by
    simpa using hb _ ⟨hh.1,hh.2.le⟩ x trivial)
  obtain ⟨hf',hd,hv'⟩ := hi r hr'
  rw [Real.rpow_natCast] at hd
  have aux {g : Field N} (hg : ContinuousOn g d.closed) (hb : norm₂ d g ≤ p.H i^(n+1)) :
      |Pairing d g F| ≤ R*p.H i^(n+1) :=
    (pair_bound s.geo hg hc).trans ((mul_le_mul hb hm (Real.sqrt_nonneg _)
      (pow_nonneg hh.1.le _)).trans_eq (mul_comm ..))
  rw [add_mul]
  constructor
  · have hh := aux (hf'.sub (continuity q i)) hd
    rw [← PulsePrep.pair_sub s.geo hf' (continuity q i) hc] at hh
    simpa only [sub_add_cancel] using!
      (abs_add_le ..).trans (add_le_add hh hz)
  intro u hu'
  obtain ⟨w,hw,hv⟩ := hv' u hu'
  rw [Real.rpow_natCast] at hv
  have h := variation_pair s.geo hw hc
  refine ⟨h.differentiableAt,?_⟩
  rw [h.deriv]
  exact (aux (cont hw.1) hv).trans (le_add_of_nonneg_right (mul_nonneg ha.le (pow_nonneg hh.1.le _)))


end Corner.Slow
