module
public import Resonant.FibreShape.Trial
public import Resonant.ShapeSelect.Wide
public import Resonant.ShapeSelect.Project
public import Resonant.ShapeSelect.Select
public import Resonant.ShapeSelect.Rates
public import Resonant.ShapeSelect.Both
public import Resonant.ShapeSelect.Leading

@[expose] public noncomputable section

-- Fibre-weighted version of Resonant.ShapeSelect.Wide
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : AxialBlock v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}

lemma axial_enlarge (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (he : coefficient S γ C ≤ A) (hs : Space ρ h γ A n)
    (hb : cell v (B.Y ρ) h n m ≤ γ/4) :
    Margin (B.levels ρ) h n m (cell v (B.Y ρ) h n m) (width A h) := by
  have ha := H.coefficient_pos
  have hf := mul_le_mul_of_nonneg_right he (sq_nonneg h)
  have hh := H.valid.hp
  have hp : 0 < ρ := H.valid.rho
  have hn : n ≠ 0 := by
    intro hn
    have ht := hs.large
    rw [hn,Nat.cast_zero,mul_zero] at ht
    linarith
  have h₀ : cell v (B.Y ρ) h n m ≤ γ/2 := hb.trans (by linarith [H.ground.pos])
  have hl := axial_spacing (B := B) (h := h) (m := m) (show n-1 < n by omega) hp
  have hr := axial_spacing (B := B) (h := h) (m := m) (Nat.lt_succ_self n) hp
  have ht := mul_lt_mul_of_pos_right hs.large (sq_pos_of_pos hh)
  have hu := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (Nat.le_succ n)) (sq_nonneg ρ))
    (sq_nonneg h)
  have hl' : cell v (B.Y ρ) h (n-1) m ≤ γ/2 :=
    le_trans (sub_nonneg.mp (le_trans (by positivity) hl)) h₀
  refine ⟨hn,?_,?_,fun s => ?_⟩
  · unfold width
    linarith only [hl,ht,hf,(abs_le.mp (axial_cell_bound H hl' true)).2,
      mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
  · rcases le_total (cell v (B.Y ρ) h (n+1) m) (γ/2) with he|he
    · unfold width
      linarith only [hr,ht,hf,hu,(abs_le.mp (axial_cell_bound H he false)).1,
        mul_pos ha (sq_pos_of_pos hh),sq_pos_of_pos hh]
    linarith only [hb,hs.small,axial_cell_large H he false]
  unfold width
  linarith only [hf,axial_cell_bound H h₀ s]

lemma axial_control (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D) :
    Corner.Duo.Controls ((H.valid.bound S).problem 0) (B.Y ρ) h := by
  have Ha : Rungs.Arc S (B.Y ρ) h (margin S γ) :=
    ⟨H.valid,H.small,(GroundBand.margin_le H.ground).trans (by norm_num)⟩
  intro y
  have ht := Ha.controls (right_mem_Icc.mpr zero_le_one) y 0
  rw [Rungs.endpoint] at ht
  exact ht

lemma axial_cluster (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (R : Resolution ((H.valid.bound S).problem 0))
    (he : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4) :
    Doublet.Cluster R (B.Y ρ) h (cell v (B.Y ρ) h n 0) (width A h) (cap S γ)
      (ix n false) (ix n true) := by
  have hp := width_pos (H.coefficient_pos.trans_le he) H.valid.hp
  have ht := axial_enlarge H he hs hb
  have hm := marks H.ground.potential (H.valid.bound S) R (L := B.levels ρ)
    (fun k => H.ordered k 0)
  refine ⟨axial_control H,hp,hr,add_nonneg (by linarith [H.ground.pos]) (abs_nonneg _),
    add_le_add hb (le_abs_self _),?_⟩
  exact fun _ hk => (ht.rim H.valid.hp hp).inside ht.pos hm hk.le
end Corner.ShapeSelect

-- Fibre-weighted version of Resonant.ShapeSelect.Project
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : AxialBlock v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}
open Quartic

lemma axial_modes (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (R : Resolution ((H.valid.bound S).problem 0)) (m : ℕ) :
    ∃ b : ℕ → Wave, (∀ i, Rep (Meridian.unit • R.basis i) (b i)) ∧
      ∀ n σ, CMode v (B.Y ρ) h m (B.levels ρ h n m σ) (b (ix n σ)) := by
  let P₀ := H.valid.bound S
  let T := Azimuth.translate (P := P₀) R m
  have hm := marks H.ground.potential P₀ T (L := B.levels ρ) (fun k => H.ordered k m)
  choose b hb hr using (P₀.data H.ground.potential m).entry T (Orbit.regular P₀ m)
  refine ⟨b,hr,fun n σ => ?_⟩
  rw [← hm]
  exact hb _

lemma axial_projection (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hu : PairFrame v (B.Y ρ) (B.levels ρ) h n m u) (hf : rapidWave f)
    (hk : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4) (hn : n ≠ 0)
    (ha : |a-cell v (B.Y ρ) h n 0| ≤ width A h/2)
    (he : Corner.Duo.Residual (B.Y ρ) h ((H.valid.bound S).problem 0).T a δ (Meridian.lift S hf))
    (hε : 0 < ε) (ht : Narrow S γ (width A h) ε δ) :
    waveNorm (Quartic.project u (star u) f) ≤ ε := by
  obtain ⟨R⟩ := resolve ((H.valid.bound S).problem 0)
  have hc := Confinement.move (axial_cluster H R hk hs hr hb) ha
  obtain ⟨b,hr',h⟩ := axial_modes H R m
  have h₁ := h n false
  have h₂ := h n true
  have hF : Quartic.Duo (b (ix n false)) (b (ix n true)) :=
    ⟨h₁.1,h₂.1,h₁.2.1,h₂.2.1,orth_fields R.basis hr' _ _ (ShapePair.diff hn)⟩
  have ho := Confinement.outside hc (travel hu) hF (covering hu h₁) (covering hu h₂)
    (hr' _) (hr' _) hf
  exact Confinement.small hc he ((travel hu).project hf).1 ho hε ht

lemma axial_splitting (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hk : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4)
    (ha : |a-cell v (B.Y ρ) h n 0| ≤ width A h/2)
    (hp : Corner.Duo.Pair (B.Y ρ) h ((H.valid.bound S).problem 0).T a (period/2) δ)
    (hε : 0 < ε) (hl : ε < 1) (ht : Narrow S γ (width A h) ε δ) (m : ℕ) :
    |B.levels ρ h n m true - B.levels ρ h n m false| ≤ 2*ε := by
  obtain ⟨R⟩ := resolve ((H.valid.bound S).problem 0)
  have hc := Confinement.move (axial_cluster H R hk hs hr hb) ha
  obtain ⟨h₁,h₂⟩ := Confinement.locate hc hp (mul_pos hc.pos hε)
    (mul_lt_of_lt_one_right hc.pos hl) ht
  have hm := marks H.ground.potential (H.valid.bound S) R (L := B.levels ρ)
    (fun k => H.ordered k 0)
  rw [hm] at h₁ h₂
  have hs' := (B.exact_levels H.valid).shift n m 0
  exact abs_le.mpr (by
    constructor <;> linarith only [hs' false,hs' true,abs_le.mp h₁,abs_le.mp h₂,
      mul_le_of_le_one_left hε.le hc.short])
end Corner.ShapeSelect

-- Fibre-weighted version of Resonant.ShapeSelect.Select
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : AxialBlock v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}

lemma axial_comparison (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hu : PairFrame v (B.Y ρ) (B.levels ρ) h n m u)
    (ho : Compass.Oriented ξ u) (hf : Corner.Orientation.Test ξ f ε)
    (hk : coefficient S γ C ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : cell v (B.Y ρ) h n 0 ≤ γ/4) (hn : n ≠ 0)
    (ha : |a-cell v (B.Y ρ) h n 0| ≤ width A h/2)
    (hT : Flux.Trial v (B.Y ρ) S h 1 a δ f G)
    (hε : 0 < ε) (he : ε ≤ 1/8)
    (ht : Narrow S γ (width A h) ε (Flux.errorFactor (B.Y ρ) * δ)) :
    |B.levels ρ h n m true - B.levels ρ h n m false| ≤ 2*ε ∧ waveNorm (f-u) ≤ 127*ε := by
  have hm := B.smooth (B.inside H.inside)
  have h₁ := hT.pair hT.conjugate B.cal H.ground.potential hm H.valid
    (right_mem_Icc.mpr zero_le_one) (Confinement.independent S hf he)
  have h₂ := hT.residual B.cal H.ground.potential hm H.valid (right_mem_Icc.mpr zero_le_one)
  rw [Rungs.endpoint] at h₁ h₂
  exact ⟨axial_splitting H hk hs hr hb ha h₁ hε (by linarith) ht m,
    hf.stable (Quartic.travel hu) ho he (axial_projection H hu hf.rapid hk hs hr hb hn ha h₂ hε ht)⟩

lemma axial_select (H : ShapeSpeed.AxialControl B S (ρ,h) γ C D)
    (hu : PairFrame v (B.Y ρ) (B.levels ρ) h n m u)
    (ho : Compass.Oriented (ShapeFrame.seed v n) u)
    (hf : ShapeTrial.AxialQuality B S ρ h n f c F δ) (hF : 0 < F)
    (hk : coefficient S γ C + 2*F ≤ A) (hs : Space ρ h γ A n) (hr : width A h ≤ 1)
    (hb : PairResolvent.center v ρ h n m ≤ γ/4) (hn : n ≠ 0)
    (hε : 0 < ε) (he : ε ≤ 1/8) (hc : c*δ ≤ ε)
    (ht : Narrow S γ (width A h) ε (Flux.errorFactor (B.Y ρ) * (F*δ))) :
    |B.levels ρ h n m true - B.levels ρ h n m false| ≤ 2*ε ∧ waveNorm (f-u) ≤ 127*ε := by
  obtain ⟨h₀,a,G,ha,hT⟩ := hf
  have h₁ : Corner.Orientation.Test (ShapeFrame.seed v n) f ε :=
    { h₀ with unit := h₀.unit.trans hc, cross := h₀.cross.trans hc }
  refine axial_comparison H hu ho h₁ (by linarith) hs hr ?_ hn ?_ hT hε he ht
  · change -v.a + (h*ρ*n)^2 + (h*((0:ℕ):ℝ))^2 ≤ γ/4
    rw [Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero]
    unfold PairResolvent.center at hb
    linarith only [hb,sq_nonneg (h*m)]
  change |a-(-v.a + (h*ρ*n)^2 + (h*((0:ℕ):ℝ))^2)| ≤ _
  rw [Nat.cast_zero,mul_zero,zero_pow (by decide : 2 ≠ 0),add_zero,width]
  apply ha.trans
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg h),
    mul_pos H.coefficient_pos (sq_pos_of_pos H.valid.hp),sq_nonneg h]
end Corner.ShapeSelect

-- Fibre-weighted version of Resonant.ShapeSelect.Rates
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : AxialBlock v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}
open ShapeZone (Zone step)
open ShapeCount (AxialReady)
variable {ι : Type} {T : Away.Regime ι} {d : ι → ℝ} {N O : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}

lemma axial_small (H : AxialReady B K S γ C ε) (J : Zone v K γ d T N O) (j : ℕ) :
    ∀ᶠ i in T.l, step (d i) (N i)^length j ≤ T.h i^(j+3) := by
  obtain ⟨D,_,hb⟩ := J.axial_step_bound H
  have ht : Tendsto (fun i => D^length j * T.h i) T.l (𝓝 0) := by
    simpa using T.zero.const_mul (D^length j)
  filter_upwards [hb,ht.eventually (ge_mem_nhds one_pos),J.axial_pos H,T.pos,J.nonzero]
    with i hi hu hp hh hn
  apply (scaled hh (ShapeZone.step_pos hp hn) hi j).trans
  rw [pow_succ' _ (j+3),← mul_assoc]
  exact mul_le_of_le_one_left (pow_nonneg hh.le _) hu

lemma axial_factor (B : AxialBlock v P) : ∃ D > 0, ∀ ρ ∈ B.K,
    0 < Flux.errorFactor (B.Y ρ) ∧ Flux.errorFactor (B.Y ρ) ≤ D := by
  obtain ⟨D,hD,h⟩ := ShapeSpeed.axial_compact_factor B
  have hp := Flux.base_pos
  refine ⟨Flux.baseSize * (1+3*D),by positivity,fun ρ hr =>
    ⟨Flux.factor_pos (B.smooth (B.inside hr)),?_⟩⟩
  exact mul_le_mul_of_nonneg_left (by linarith [h _ hr]) hp.le
end Corner.ShapeSelect

-- Fibre-weighted version of Resonant.ShapeSelect.Both
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : AxialBlock v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}
open ShapeZone (Zone step)
open ShapeCount (AxialReady)
variable {ι : Type} {T : Away.Regime ι} {d : ι → ℝ} {N O : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}

lemma axial_input (H : AxialReady B K S γ C ε) (J : Zone v K γ d T N O)
    (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (j : ℕ) :
    ∃ c > 0, ∃ F > 0, ∀ᶠ i in T.l, ShapeTrial.AxialQuality B S (d i) (T.h i) (N i)
      (ShapeTrial.approx U (length j) (d i) (T.h i) (N i)) c F (step (d i) (N i)^length j) := by
  exact ShapeTrial.axial_along H J hZ ha (3*j+10)

lemma axial_bounds (H : AxialReady B K S γ C ε) (J : Zone v K γ d T N O)
    (hc : 0 < c) (hF : 0 < F) (hj : 0 < j) :
    ∃ A, coefficient S γ C + 2*F ≤ A ∧ ∀ᶠ i in T.l,
      Space (d i) (T.h i) γ A (N i) ∧ width A (T.h i) ≤ 1 ∧ T.h i^j ≤ 1/8 ∧
      c*step (d i) (N i)^length j ≤ T.h i^j ∧
      Narrow S γ (width A (T.h i)) (T.h i^j)
        (Flux.errorFactor (B.Y (d i)) * (F*step (d i) (N i)^length j)) := by
  let A := |coefficient S γ C| + 2*F
  have hA : 0 < A := by unfold A; positivity
  obtain ⟨D,hD,hb⟩ := axial_factor B
  have hw : Tendsto (fun i => width A (T.h i)) T.l (𝓝 0) := by
    simpa [width] using (T.zero.pow 2).const_mul (A+1)
  have ht : Tendsto (fun i => T.h i^j) T.l (𝓝 0) := by simpa [hj.ne'] using T.zero.pow j
  have hu : Tendsto (fun i => c*T.h i^3) T.l (𝓝 0) := by simpa using (T.zero.pow 3).const_mul c
  refine ⟨A,add_le_add (le_abs_self _) le_rfl,?_⟩
  filter_upwards [J.axial_space H A,hw.eventually (ge_mem_nhds one_pos),
    ht.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/8)),hu.eventually (ge_mem_nhds one_pos),
    axial_small H J j,T.down.eventually (fit H.ground.pos hA hF hD S j),
    J.axial_inside H,J.axial_pos H,J.nonzero,T.pos] with i hs hr h₁ h₂ hd he hi hp hn hh
  obtain ⟨hf,hf'⟩ := hb _ (interior_subset hi)
  refine ⟨hs,hr,h₁,?_,he _ hf hf' _ (pow_nonneg (ShapeZone.step_pos hp hn).le _) hd⟩
  apply (mul_le_mul_of_nonneg_left hd hc.le).trans
  rw [pow_add,mul_left_comm]
  exact mul_le_of_le_one_right (pow_nonneg hh.le _) h₂

theorem axial_both (H : AxialReady B K S γ C ε) (J : Zone v K γ d T N O)
    (hZ : ShapePeel.AxialExpansion B Z)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (hj : 0 < j) :
    ∀ᶠ i in T.l,
      |B.levels (d i) (T.h i) (N i) (O i) true - B.levels (d i) (T.h i) (N i) (O i) false| ≤
        2*T.h i^j ∧
      waveNorm (ShapeTrial.approx U (length j) (d i) (T.h i) (N i) -
        ShapeFrame.axial_waves B (d i) (T.h i) (N i) (O i)) ≤ 127*T.h i^j := by
  obtain ⟨c,hc,F,hF,hf⟩ := axial_input H J hZ ha j
  obtain ⟨A,hA,hb⟩ := axial_bounds H J hc hF hj
  filter_upwards [hf,hb,J.axial_point H,J.axial_pair H,J.bound,J.nonzero,T.pos] with i hq hh ht hP hm hn hp
  obtain ⟨hs,hr,h₁,h₂,h₃⟩ := hh
  exact axial_select ht hP.1 hP.2 hq hF hA hs hr hm hn (pow_pos hp _) h₁ h₂ h₃
end Corner.ShapeSelect

-- Fibre-weighted version of Resonant.ShapeSelect.Leading
namespace Corner.ShapeSelect
open Set Filter Topology Metric MeasureTheory TopologicalSpace Meridian Strip
open scoped Classical NNReal ContDiff ComplexConjugate InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open ShapeStrip GroundBand Rayleigh ShapePair Rungs
open Passage (ix)
variable {v : Normal} {P : Revolution} {K I : Set ℝ} {M : Cylinder} {S : Scale}
  {a b h t x z r s c C ρ ε δ κ η α γ A D F : ℝ} {l m n j i : ℕ}
  {u f w e g ξ : Wave} {B : AxialBlock v P} {G : Axis → Wave}
  {Q : Problem S} {R : Resolution Q} {L : Levels}
open ShapeZone (Zone step)
open ShapeCount (AxialReady)
variable {ι : Type} {T : Away.Regime ι} {d : ι → ℝ} {N O : ι → ℕ}
  {Z : ShapePencil.Entries} {U : ShapeAmp.Terms} {E : ShapeAmp.Energy}

lemma axial_near (H : AxialReady B K S γ C ε) (J : Zone v K γ d T N O)
    (ha : ShapeFlow.Series v (interior B.K) (ShapePencil.powers Z) U E) (j : ℕ) :
    ∃ L > 0, ∀ᶠ i in T.l,
      waveNorm (ShapeFrame.seed v (N i) - ShapeTrial.approx U (j+1) (d i) (T.h i) (N i))
        ≤ L*step (d i) (N i) ∧ rapidWave (ShapeTrial.approx U (j+1) (d i) (T.h i) (N i)) := by
  obtain ⟨L,hL,hl⟩ := ShapeTrial.near (D := ShapeTrial.axial_slab H) ha j
  refine ⟨L,hL,?_⟩
  filter_upwards [ShapeTrial.axial_windows H J] with i hi
  obtain ⟨q,hρ,hh,hn⟩ := hi
  rw [← hρ,← hh,← hn]
  have hr := ShapeTrial.wave_rapid ha (j+1) q
  exact ⟨(WaveGram.symm (ShapeFrame.seed_rapid B.cal q.n) hr).trans_le (hl q),hr⟩

theorem axial_leading (H : AxialReady B K S γ C ε) : ShapeZone.AxialLeading B K γ := by
  obtain ⟨Z,U,E,hZ,ha⟩ := ShapePeel.axial_series B
  intro ι d T N O J
  obtain ⟨L,hL,hl⟩ := axial_near H J ha 14
  have ht : Tendsto (fun i => L*step (d i) (N i) + 127*T.h i^1) T.l (𝓝 0) := by
    simpa only [mul_zero,zero_pow (by decide : 1 ≠ 0),add_zero] using
      (((J.axial_step_zero H).const_mul L).add ((T.zero.pow 1).const_mul 127))
  apply squeeze_zero' (Eventually.of_forall fun _ => Quartic.wave_nonneg _) _ ht
  filter_upwards [hl,axial_both H J hZ ha (show 0 < 1 by decide),J.axial_pair H] with i hi hb hu
  have he := Trial.wave_add (sub_rapid (ShapeFrame.seed_rapid B.cal (N i)) hi.2)
    (sub_rapid hi.2 hu.1.1)
  rw [sub_add_sub_cancel] at he
  exact he.trans (add_le_add hi.1 hb.2)

theorem axial_splitting_order (H : AxialReady B K S γ C ε) (J : Zone v K γ d T N O)
    (hj : 0 < j) : ∀ᶠ i in T.l,
    |B.levels (d i) (T.h i) (N i) (O i) true - B.levels (d i) (T.h i) (N i) (O i) false|
      ≤ 2*T.h i^j := by
  obtain ⟨_,_,_,hz,ha⟩ := ShapePeel.axial_series B
  exact (axial_both H J hz ha hj).mono fun _ hi => hi.1
end Corner.ShapeSelect
