module
public import Resonant.InverseSquare.Locate

@[expose] public noncomputable section
namespace Corner.InverseSquare
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {F : Bool → Line} {f g : Line} {a b x y h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
open Centers Azimuth
variable {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
variable {H : Family}


lemma transfer_window (hA : 0 < A) (hh : 0 < h) (hb : h * (↑(k+1) : ℝ) ≤ B)
    (hq : 2*A*B^6 ≤ (q:ℝ)) : 2*A*h^6 ≤ window q k := by
  rw [window,le_div_iff₀ (by positivity),mul_assoc,← mul_pow]
  exact le_trans (by gcongr) hq

lemma Sparse.separate (R : Roots v K U H j C) (hx : Sparse H j d M.ρ)
    (hv : Calibrated v) (hm : ModelSmooth M) (ht : M.toroidal = true)
    (hk : M.ρ ∈ K) (hw : Waves v M (U M.ρ) ψ) : SeparateDegrees v M := by
  have ha := hv.2.2.2.2.1
  obtain ⟨A,hA,hc⟩ := R.locate ha hm ht hk hw
  obtain ⟨a,ha',B,_,hb⟩ := bounds ha hm.1 ht hw
  obtain ⟨q,hq⟩ := exists_nat_gt (2*A*B^6)
  obtain ⟨k,hk'⟩ := eventually_atTop.1 (hx.gap q)
  filter_upwards [eventually_mem_nhdsWithin,hc,hb,Azimuth.many (L := U M.ρ) ha' B (max j k),
    different hv hm ht hw d,exact_levels hv hm hw.1] with h hp he hr hu hd hz
  rintro m ⟨w,hw',u,hu'⟩ l ⟨w',hw'',u',hu''⟩
  by_contra hne
  obtain ⟨n,σ,rfl⟩ := hz.covers m w u hu'
  obtain ⟨i,τ,rfl⟩ := hz.covers l w' u' hu''
  obtain ⟨hn,hi⟩ := hd n m σ i l τ hw' hw'' hne
  have h₁ := hu hr n m σ hw'
  have h₂ := hu hr i l τ hw''
  let t := max (n+m) (i+l)
  have ht₁ : n+m ≤ t := le_max_left ..
  have ht₂ : i+l ≤ t := le_max_right ..
  have hgap := hk' t (by omega) n m i l σ τ ht₁ ht₂ (by omega) (by omega) hi.le hn
  have hb' : h * (↑(t+1) : ℝ) ≤ B := by
    rcases le_total (n+m) (i+l) with hh|hh
    · simpa [t,max_eq_right hh] using hr.upper i l τ hw''
    simpa [t,max_eq_left hh] using hr.upper n m σ hw'
  apply (not_le_of_gt hgap)
  refine (abs_sub_le _ ((h^2)⁻¹) _).trans ?_
  rw [abs_sub_comm _ (inverse (H i l τ) M.ρ)]
  exact (add_le_add (he n m σ hw') (he i l τ hw'')).trans
    ((le_of_eq (by ring : A*h^6 + A*h^6 = 2*A*h^6)).trans (transfer_window hA hp hb' hq.le))


end Corner.InverseSquare
