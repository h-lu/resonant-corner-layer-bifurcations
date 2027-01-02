module
public import Resonant.Zoom.Trace

@[expose] public noncomputable section
namespace Corner.Zoom
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti TauCeti.PDE
  Elliptic Flatten Physical Up
open scoped ContDiff RealInnerProductSpace NNReal Distributions
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {N n : ℕ} {d : Data N} {hd : Geometry d} {O : Opens (E N)} {Ω : Set (E N)}
variable {x y e v a : E N} {r s : ℝ} {f g u : Field N} {F Φ : E N → E N}
variable {ι : Type} {l : Filter ι} {A P Q : ι → Field N}

open Outside
variable {U : Ultrafilter ι} {b a : ι → E N} {r h c : ι → ℝ}

variable {B θ : ℝ} {M : ℕ}



lemma small_power (hh : Tendsto h l (𝓝 0)) (hs : 0 < s) :
    Tendsto (fun i => h i^s) l (𝓝 0) := by
  simpa only [Real.zero_rpow hs.ne'] using hh.rpow_const (p := s) (.inr hs.le)

lemma View.state_tangent (V : View U d a h y) (hd : Geometry d)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i)) :
    FlatAlong (d.normal y) (limF U (state d a h A)) := by
  intro j x
  obtain ⟨b,r,s,S⟩ := V.slice hd x
  have hu := S.scaled hd (V.state_jets hd hm) (U := U) rfl 1 (standard j)
  have hq := S.scaled hd (V.gap_jets hd) (U := U) rfl 1 (standard j)
  simp only [dir] at hu hq
  have h0 := V.gap_tangent hd x (standard j)
  unfold gap at h0
  rw [h0] at hq
  have hp := (small_power V.zero (sub_pos.mpr ho.2.2)).const_mul B
  have hh := hp.add hq.abs
  rw [mul_zero,abs_zero,zero_add] at hh
  apply abs_nonpos_iff.mp
  refine le_of_tendsto_of_tendsto hu.abs hh ?_
  have ht := ho.1
  filter_upwards [V.pos,S.short hd,S.view.center,hm] with i hi hr hy hs
  simp only [pow_one,mul_inv_cancel₀ hi.ne',one_mul]
  refine (trace_cov hd hy hr (interior_smooth hd hs.1) 1 (fun _ => standard j)).trans
    (add_le_add ?_ le_rfl)
  apply (cov_le d _ _ _ (fun _ => j)).trans
  simpa only [Nat.cast_one,mul_one] using hs.2.2.2.1 (b i) hy (h i*r i) hr 1 (by omega)

lemma View.state_limit (V : View U d a h y) (hd : Geometry d)
    (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i)) (x : E N) :
    Lap (limF U (state d a h A)) x =
      (limF U (state d a h A) x)^2 - (limF U (gap d a h) x)^2 := by
  have hu := V.state_jets hd hm
  have hg := V.gap_jets hd
  have hp := (lap_inf (hd.mean_smooth y V.base.1)).continuousAt.tendsto.comp
    (V.moved (tendsto_const_nhds (x := x)))
  have he := (((hu.bdd.lim x).mul (hu.bdd.lim x)).sub
    ((hg.bdd.lim x).mul (hg.bdd.lim x))).sub (V.zero.mul hp)
  simp only [zero_mul,sub_zero,← sq] at he
  apply tendsto_nhds_unique (hu.laplacian x)
  apply he.congr'
  filter_upwards [hm,V.inside hd ‖x‖] with i hi hx
  simpa [sq,Function.comp_def] using (state_identity hd hi.1 (hx x le_rfl)).symm

def Entire (κ C : ℝ) (V : ℝ → ℝ) :=
  ContDiff ℝ ∞ V ∧ (∀ s, -iteratedDeriv 2 V s + (V s)^2 = (κ*s)^2) ∧
    ∀ s, abs (V s - |κ*s|) ≤ C

lemma View.entire (V : View U d a h y) (hd : Geometry d)
    (ho : Orders M θ) (hm : ∀ᶠ i in U, Member d B M θ (h i) (A i)) :
    Entire (d.κ y) B (trace (d.normal y) (limF U (state d a h A))) := by
  have ht := V.state_tangent hd ho hm
  have hs := V.state_jets hd hm
  refine ⟨trace_smooth hs.smooth _,fun s => ?_,fun s => ?_⟩
  · rw [← ht.lap (normal_norm hd V.base) hs.smooth,V.state_limit hd hm,V.gap_line hd]
    unfold trace
    ring
  · rw [← V.gap_line hd]
    let x := s • d.normal y
    exact le_of_tendsto ((hs.bdd.lim x).sub ((V.gap_jets hd).bdd.lim x).abs).abs
      ((V.matching hd hm ‖x‖).mono fun i hi => hi x le_rfl)

end Corner.Zoom

