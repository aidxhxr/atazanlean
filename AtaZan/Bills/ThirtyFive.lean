import AtaZan.Charter
/-! Lower the President's minimum age from forty to thirty-five. -/
namespace AtaZan

bill ThirtyFive "The President may be elected from the age of thirty-five" where
  in a43 replace "не моложе сорока лет" with "не моложе тридцати пяти лет"
  in a43 kk replace "қырық жасқа толған" with "отыз бес жасқа толған"

#lint ThirtyFive
#test ThirtyFive

end AtaZan
