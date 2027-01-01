module
public import Resonant.FibreCurve.Pencil
public import Resonant.FibreModel.Small
public import Resonant.WaveBounds.Frame
public import Resonant.WaveBounds.Actual
public import Resonant.WaveBounds.Orders
public import Resonant.WaveBounds.Interpolate
public import Resonant.SupWave.Tail
public import Resonant.SupWave.Expansion
public import Resonant.CubicDecay.Actual
public import Resonant.CubicDecay.Decay
public import Resonant.CubicDecay.Identity
public import Resonant.Carrier.Models
public import Resonant.SmallRoot.Meridian

@[expose] public noncomputable section
set_option linter.concreteInstances false
variable [warp : Corner.FibreGauge.Warp]

-- Fibre-weighted version of Resonant.WaveBounds.Frame
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}

lemma axial_basis_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hr : Compass.Ready v M S L ψ c C)
    {F : Point v M S L ψ c C → Wave} (σ : Bool)
    (hf : ∀ q, CMode v M q.h 0 (L q.h q.n 0 σ) (F q)) :
    Tame (regime v M S L ψ c C) F := by
  let R := regime v M S L ψ c C
  have hh : ∀ᶠ q in R.l, Doublet.BandAt v M S L c C (R.h q) :=
    Eventually.of_forall Point.band
  have ht : ∀ᶠ q in R.l, |L q.h q.n 0 σ| ≤ 3*c :=
    Eventually.of_forall fun q => GraphBounds.bound q.band q.near σ
  exact ⟨fun q => (hf q).1,GraphBounds.eigen (TubeJets.axial_plane_coefficients hv hd hD hm R S)
    hv hm.1 (mul_nonneg (by norm_num) hr.small.le) ht hh (Eventually.of_forall hf)⟩

theorem axial_frame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hr : Compass.Ready v M S L ψ c C) :
    Tame (regime v M S L ψ c C) Point.wave := by
  let R := regime v M S L ψ c C
  have he := axial_basis_tame hv hd hD hm hr (F := Point.first) false fun q => q.basis.left
  have hf := axial_basis_tame hv hd hD hm hr (F := Point.second) true fun q => q.basis.right
  have h₁ : Cost R false (fun q => bracket q.first q.wave) :=
    Cost.of_le (Rate.const R zero_le_one) (Eventually.of_forall fun q => q.coord q.basis.left)
  have h₂ : Cost R false (fun q => bracket q.second q.wave) :=
    Cost.of_le (Rate.const R zero_le_one) (Eventually.of_forall fun q => q.coord q.basis.right)
  exact ((he.mul h₁).add (hf.mul h₂)).congr Point.eq
end Corner.WaveBounds

-- Fibre-weighted version of Resonant.WaveBounds.Actual
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}

theorem axial_actual_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (hr : Compass.Ready v M S L ψ c C) :
    Tame (regime v M S L ψ c C) actual :=
  (axial_frame hv hd hD hm hr).demod (frequency hm.1 ..)
end Corner.WaveBounds

-- Fibre-weighted version of Resonant.WaveBounds.Orders
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}
open Ripple Harmonics
variable {Z Y : Window v M → Wave} {B : ℝ → Wave} {p : Window v M}
variable {Y₀ : ℕ → ι → Wave}

lemma axial_residual_tame (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) :
    Tame (orders (regime v M S L ψ c C)) (residual A) :=
  (axial_actual_tame hv hd hD hm H.ready).raise.sub
    (uniform_tame _ (Y₀ := fun j => trunc A (j+2))
      (fun j => trunc_rapid H (j+2)) (fun j => trunc_bound hv hm.1 H (j+2)))
end Corner.WaveBounds

-- Fibre-weighted version of Resonant.WaveBounds.Interpolate
namespace Corner.WaveBounds
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away GraphBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {σ : Bool} {α β : ℂ}
  {f g u w e d : Wave} {s r : List Letter} {D : Letter}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave} {X : ι → ℂ} {N : ι → ℕ}
variable {q : Point v M S L ψ c C}
open Ripple Harmonics
variable {Z Y : Window v M → Wave} {B : ℝ → Wave} {p : Window v M}
variable {Y₀ : ℕ → ι → Wave}

theorem axial_weighted_L2 (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (s : List Letter) :
    Cost (orders (regime v M S L ψ c C)) true (fun p => waveNorm (run s (residual A p))) :=
  interpolation (axial_residual_tame hv hd hD hm H) (residual_small H) s
end Corner.WaveBounds

-- Fibre-weighted version of Resonant.SupWave.Tail
namespace Corner.SupWave
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open Orbit
variable {q : Point v M S L ψ c C}

lemma axial_below (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A)
    (hk : Majorant K) (j : ℕ) :
    ∃ B > 0, ∀ᶠ q in (regime v M S L ψ c C).l,
      K (actual q - trunc A j q) ≤ B*q.h^j := by
  have he := hk.small (R := orders (regime v M S L ψ c C)) (F := WaveBounds.residual A) (axial_weighted_L2 hv hd hD hm H)
  have hu := eventually_orders.mp (he j)
  obtain ⟨n,hn,ht⟩ := ((eventually_ge_atTop j).and hu).exists
  obtain ⟨B,hB,hf⟩ := tail hv hm.1 H hk (show j ≤ n+2 by omega)
  refine ⟨1+B,by positivity,?_⟩
  filter_upwards [ht] with q hq
  have h₀ : K (actual q - trunc A (n+2) q) ≤ q.h ^ j := by
    change ‖K (actual q - trunc A (n+2) q)‖ ≤ q.h ^ (j:ℝ) at hq
    rwa [Real.norm_of_nonneg (hk.nonneg _),Real.rpow_natCast] at hq
  have ha := (axial_actual_tame hv hd hD hm H.ready).rapid q
  have h₁ := trunc_rapid H (n+2) q
  have h₂ := trunc_rapid H j q
  rw [add_mul,one_mul,← sub_add_sub_cancel (actual q) (trunc A (n+2) q) (trunc A j q)]
  exact (hk.triangle (sub_rapid ha h₁) (sub_rapid h₁ h₂)).trans (add_le_add h₀ (hf q))
end Corner.SupWave

-- Fibre-weighted version of Resonant.SupWave.Expansion
namespace Corner.SupWave
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open Orbit
variable {q : Point v M S L ψ c C}

lemma axial_pointwise (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (i j n : ℕ) :
    ∃ B > 0, ∀ᶠ q in (regime v M S L ψ c C).l,
      WaveError (actual q - trunc A n q) i j (B*(q.h/q.momentum)^n) := by
  obtain ⟨K,hk,he⟩ := sobolev i j
  obtain ⟨B,hB,ht⟩ := axial_below hv hd hD hm H hk n
  refine ⟨B*(1+Passage.high v)^n,by unfold Passage.high; positivity,?_⟩
  filter_upwards [ht] with q hq z x
  exact (he (sub_rapid (demod_rapid q.frame.1 q.n) (trunc_rapid H n q)) z x).trans
    (hq.trans (restore hv q hB n))

theorem axial_expansion (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) :
    WaveExpansion v M L ψ (Compass.angles v M) c := by
  refine ⟨coefficient v M A,fun l k hk => ⟨coefficient_rapid H.beta (H.amplitude l) k,
    coefficient_regular hm.1 H.beta (H.amplitude l) hk⟩,?_⟩
  intro i j J
  obtain ⟨B,hB,ht⟩ := axial_pointwise hv hd hD hm H i j (J+1)
  let P (h : ℝ) (n : ℕ) := WaveError (demodulate n (ψ h n 0) -
    (LeadingWave v (Compass.angles v M h n 0) +
      ∑ l ∈ Finset.range J, h^(l+1) • coefficient v M A (l+1) (meridianK M h n))) i j
      (B*(h/meridianK M h n)^(J+1))
  have hu : ∀ᶠ q in (regime v M S L ψ c C).l, P q.h q.n := by
    filter_upwards [ht] with q hq
    rw [truncate H.ground] at hq
    exact hq
  refine ⟨B,hB,?_⟩
  filter_upwards [WaveBounds.uniform H.ready hu] with h hh n m hn _
  have h₀ := hn.1.resolve_left (by simp [hm.2.1])
  subst m
  exact hh n hn
end Corner.SupWave

-- Fibre-weighted version of Resonant.CubicDecay.Actual
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma axial_demodulated (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) :
    Slow (WaveBounds.regime v M S L ψ c C) actual := by
  intro n
  obtain ⟨K,hk,he⟩ := valuation
  have hg : Majorant (fun f => waveNorm f + K f) := (Majorant.word []).add hk
  obtain ⟨B,hB,ht⟩ := axial_below hv hd hD hm H (majorant_x hg n) 0
  refine ⟨B,hB,?_⟩
  filter_upwards [ht] with q hq
  simp only [trunc,Triangular.eval,Finset.range_zero,Finset.sum_empty,sub_zero,pow_zero,
    mul_one] at hq
  have hh := rapid_x (demod_rapid q.frame.1 q.n) n
  exact ⟨hh,(le_add_of_nonneg_right (hk.nonneg _)).trans hq,fun z x =>
    (he hh z x).trans ((le_add_of_nonneg_left (Quartic.wave_nonneg _)).trans hq)⟩
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.CubicDecay.Decay
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

lemma axial_pair_estimate (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (d : ℕ) :
    ∃ B > 0, ∀ᶠ q in (WaveBounds.regime v M S L ψ c C).l,
      let f := actual q
      let g := Carrier.axial_mult M q.h (f * f)
      ‖osc q.n (star f) g‖ ≤ B*q.h^d ∧ ‖osc (3*q.n) f g‖ ≤ B*q.h^d := by
  have hf := axial_demodulated hv hd hD hm H
  have hg := (hf.mul hf).axial_source hm.1
  have ha : 0 < Passage.low v / M.ρ := div_pos (Passage.pos_low hv.a_pos) hm.1.1
  have he : ∀ᶠ q in (WaveBounds.regime v M S L ψ c C).l, Passage.low v / M.ρ ≤ q.h * q.n :=
    Eventually.of_forall (window hm.1)
  have hh := he.mono fun q hq => hq.trans (mul_le_mul_of_nonneg_left
    (show (q.n:ℝ) ≤ ((3*q.n:ℕ):ℝ) by exact_mod_cast (by omega : q.n ≤ 3*q.n)) q.band.valid.hp.le)
  obtain ⟨U,hU,h₁⟩ := estimate (N := fun q => q.n) hf.conjugate hg ha he d
  obtain ⟨V,hV,h₂⟩ := estimate (N := fun q => 3*q.n) hf hg ha hh d
  refine ⟨U+V,by positivity,?_⟩
  filter_upwards [h₁,h₂] with q hu hv'
  have hp := pow_nonneg q.band.valid.hp.le d
  exact ⟨hu.trans (mul_le_mul_of_nonneg_right (by linarith : U ≤ U+V) hp),
    hv'.trans (mul_le_mul_of_nonneg_right (by linarith : V ≤ U+V) hp)⟩
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.CubicDecay.Identity
namespace Corner.CubicDecay
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Words
open Away WaveBounds
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {S : Scale} {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {c C h t k a b z x : ℝ} {i j n m l : ℕ} {α β : ℂ}
  {f g u w : Wave} {s r : List Letter} {D : Letter} {p : Orbit.Plane}
  {A : RaySeries.Terms} {d₁ : Data 2} {D₁ : Set (Corner.E 2)}
  {ι : Type} {R : Regime ι} {F G : ι → Wave}
  {K B : Wave → ℝ} {φ : Orbit.Plane → ℂ}
open SupWave
variable {N : ι → ℕ} {Y : ι → Strip.Field} {P : Strip.Field}
  {X : ι → ℂ} {W : ι → Wave} {d : ℕ}

theorem axial_oscillation (hv : Calibrated v) (hd : Geometry d₁) (hD : Label d₁ D₁)
    (hm : AxialPlaneModel v d₁ D₁ M) (H : WaveGram.Approximation v M S L ψ c C A) (d : ℕ) :
    ∃ B > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n, NearEnergy v M L c h n 0 →
      AxialBound M h (ψ h n 0) (B*h^d) := by
  obtain ⟨B,hB,he⟩ := axial_pair_estimate hv hd hD hm H d
  refine ⟨8*B,by positivity,WaveBounds.uniform H.ready ?_⟩
  filter_upwards [he] with q hq α ha
  have h₁ := hq.1
  have h₂ := hq.2
  rw [← axial_one,actual,tone_cancel] at h₁
  rw [← axial_three,actual,tone_cancel] at h₂
  rw [mul_assoc]
  exact axial_real_bound q.band.valid q.frame.1 ha h₂ h₁
end Corner.CubicDecay

-- Fibre-weighted version of Resonant.Carrier.Models
namespace Corner.Carrier
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Meridian
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g w : Wave} {a b x y h c r t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
variable {S : Scale} {P : Strip.Bound S M h} {u : Wave} {l k : ℕ}
open Centers Quartic
variable {σ τ : Bool}
variable {p q : ℝ} {s : ℂ}
variable {e d ξ ζ : Wave} {α β γ μ : ℂ}
variable {R : ℝ} {z : ℝ}
open Asymptotics Trial FlatForm
variable {F G Y U V : Line} {a₀ a₁ a₂ a₃ : ℝ → ℂ}
variable {d₀ : Data 2} {D : Set (Corner.E 2)}
  {P₀ : Revolution} {K : Set ℝ} {Y₀ : ℝ → Cylinder}
  {L₀ : ℝ → Levels} {W : ℝ → Traveling}

theorem axial_curve_pair (hv : Calibrated v) (hd : Geometry d₀) (hD : Label d₀ D)
    (hm : AxialPlaneModel v d₀ D M) (hw : Waves v M L ψ) : AxialOnePair v M L ψ :=
  axial_one_pair hv hm.1 hw (Band.axial_plane hv hd hD hm)
end Corner.Carrier

-- Fibre-weighted version of Resonant.SmallRoot.Meridian
namespace Corner.SmallRoot
open Set Filter Topology MeasureTheory Meridian
open scoped Classical ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 460000
open CenterRank (single)
open BandRank (Slice box)
open BlockDegree (Ready Narrow AxialEnough)
open Away (Regime)
open Centers (admissible)
variable {k n m j p : ℕ} {x y : E k} {a b c h t ε K J T S δ ρ C : ℝ}
  {v : Normal} {M : Cylinder} {A : Set ℝ} {L : Levels} {ψ : Traveling} {σ : Bool}
  {e : Fin k → Packet 1} {u w z : Packet 1} {l : ℤ} {f g : Wave} {α β : ℂ}
  {ι : Type} {R : Regime ι} {Z : ℕ → ℝ}
variable {d : Data 2} {D : Set (E 2)} {c₀ : ℝ} {W : Scale} {B : RaySeries.Terms}

lemma axial_curve_oscillates (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hm : AxialPlaneModel v d D M) (H : WaveGram.Approximation v M W L ψ c C B) :
    AxialOscillates M L ψ := by
  intro K
  obtain ⟨j,hj⟩ := exists_nat_gt K
  obtain ⟨b,hb,he⟩ := CubicDecay.axial_oscillation hv hd hD hm H j
  filter_upwards [he,CubicDecay.absorb b hj,Azimuth.small_pow (k:=9) (by decide) H.ready.small]
    with h hi ht hc n σ ha α hα
  exact (hi n (Quartic.zero_near (ha.trans hc.le)) α hα).trans ht

theorem axial_curve (hv : Calibrated v) (hd : Geometry d) (hD : Label d D)
    (hm : AxialPlaneModel v d D M) :
    ∃ L ψ, Waves v M L ψ ∧ MeanWindow.Separate v M ∧ AxialEnough v M := by
  obtain ⟨L,hl⟩ := Azimuth.exists_levels hv hm.1
  obtain ⟨W,ψ,c,C,B,H⟩ := WaveGram.axial_plane hv hd hD hm hl
  have hw := H.complete hm.2.1 hl (SupWave.axial_expansion hv hd hD hm H)
  have hf : M.toroidal = true → False := fun ht => by simp [hm.2.1] at ht
  have hs : MeanWindow.Separate v M := fun ht => (hf ht).elim
  exact ⟨L,ψ,hw,hs,axial_enough hv hm.1 hw hs (Carrier.axial_curve_pair hv hd hD hm hw)
    (axial_curve_oscillates hv hd hD hm H) fun ht => (hf ht).elim⟩
end Corner.SmallRoot
